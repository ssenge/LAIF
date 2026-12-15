-- Formalization of the proof of Theorem 1 (reduction) for quantum polynomial factoring.
-- Extends PolyFactor.lean (namespace PolyFactor; DivisorCover, ell, lcmList, algCost).
import Mathlib
import PolyFactor
namespace PolyFactor
open Polynomial

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- (A) A squarefree monic polynomial all of whose irreducible factors have degree greater than `t` has at most `deg f / t`
irreducible factors: the degrees of the normalized irreducible factors add up to `deg f`. -/
theorem few_factors (f : K[X]) (hf : f.Monic) (hsq : Squarefree f) (t : ℕ) (ht : 0 < t)
    (hbig : ∀ g : K[X], Irreducible g → g ∣ f → t < g.natDegree) :
    (UniqueFactorizationMonoid.normalizedFactors f).card * t ≤ f.natDegree := by
  have hf0 : f ≠ 0 := hf.ne_zero
  have hprod : (UniqueFactorizationMonoid.normalizedFactors f).prod = f := by
    rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hf0, normalize_eq_self_iff_monic hf0 |>.mpr hf]
  have hmon : ∀ g ∈ UniqueFactorizationMonoid.normalizedFactors f, g.Monic := fun g hg =>
    Polynomial.monic_normalize (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg).ne_zero
      |> fun h => by
        have := UniqueFactorizationMonoid.normalize_normalized_factor g hg
        rwa [← this]
  have hdeg : f.natDegree = ((UniqueFactorizationMonoid.normalizedFactors f).map natDegree).sum := by
    conv_lhs => rw [← hprod]
    exact natDegree_multiset_prod_of_monic _ hmon
  rw [hdeg]
  have : ∀ x ∈ (UniqueFactorizationMonoid.normalizedFactors f).map natDegree, t ≤ x := by
    intro x hx
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hx
    exact (hbig g (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg)
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg)).le
  have h2 := Multiset.card_nsmul_le_sum this
  simpa [Multiset.card_map, smul_eq_mul] using h2

/-- In `K[X]/(g)` with `g` irreducible of degree `d` over a field with `q` elements, every element satisfies
`a ^ (q ^ (k d)) = a`, since the quotient is a field with `q ^ d` elements. -/
theorem adjoinRoot_frob {g : K[X]} (hg : Irreducible g) (a : AdjoinRoot g) (k : ℕ) :
    a ^ (Fintype.card K ^ (k * g.natDegree)) = a := by
  haveI : Fact (Irreducible g) := ⟨hg⟩
  haveI hfin : Module.Finite K (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  haveI : Finite (AdjoinRoot g) := Module.finite_of_finite K
  letI : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot g) = Fintype.card K ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hg.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
  have h1 : ∀ b : AdjoinRoot g, b ^ (Fintype.card K ^ g.natDegree) = b := by
    intro b; rw [← hcard]; exact FiniteField.pow_card b
  induction k with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, pow_add, mul_comm, pow_mul, h1, ih]

/-- (C) An irreducible `g` divides `X ^ (q ^ s) - X ^ (q ^ s')` whenever `deg g` divides `s - s'`. -/
theorem small_factor_divides (g : K[X]) (hg : Irreducible g) (s s' : ℕ)
    (hd : (g.natDegree : ℤ) ∣ (s : ℤ) - (s' : ℤ)) :
    g ∣ (X ^ (Fintype.card K ^ s) - X ^ (Fintype.card K ^ s')) := by
  have key : ∀ u v : ℕ, (g.natDegree : ℤ) ∣ (v : ℤ) - (u : ℤ) → u ≤ v →
      g ∣ (X ^ (Fintype.card K ^ v) - X ^ (Fintype.card K ^ u)) := by
    intro u v h huv
    obtain ⟨k, hk⟩ := h
    have hv : v = u + k.toNat * g.natDegree := by
      have hk0 : 0 ≤ k := by
        by_contra hneg
        push_neg at hneg
        have : (g.natDegree : ℤ) * k < 0 :=
          mul_neg_of_pos_of_neg (by exact_mod_cast hg.natDegree_pos) hneg
        omega
      have : (v : ℤ) = u + k.toNat * g.natDegree := by
        rw [Int.toNat_of_nonneg hk0]; linarith
      exact_mod_cast this
    haveI : Fact (Irreducible g) := ⟨hg⟩
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_pow, AdjoinRoot.mk_X, hv,
      sub_eq_zero, pow_add, pow_mul, adjoinRoot_frob hg]
  rcases le_total s' s with h | h
  · exact key s' s (by simpa using hd) h
  · exact (dvd_sub_comm).1 (key s s' (by have := hd.neg_right; simpa using this) h)

/-- An element of a list divides the fold of `Nat.lcm` over the list. -/
theorem dvd_foldr_lcm : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ∣ l.foldr Nat.lcm 1
  | [], x, h => by simp at h
  | a :: l, x, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (dvd_foldr_lcm h).trans (Nat.dvd_lcm_right _ _)

/-- (B) For `f` monic and squarefree, `a ^ (q ^ L) = a` for all `a` in `K[X]/(f)`, where `L` is the lcm of the degrees of the
irreducible factors of `f` (Chinese remainder theorem and the Frobenius map on each factor field). -/
theorem frobenius_order_dvd_lcm (f : K[X]) (hf : f.Monic) (hsq : Squarefree f) (k : ℕ) :
    ∃ L : ℕ, L = ((UniqueFactorizationMonoid.normalizedFactors f).toList.map (fun g => g.natDegree)).foldr Nat.lcm 1 ∧
      ∀ a : AdjoinRoot f, (a ^ (Fintype.card K ^ L)) = a := by
  refine ⟨_, rfl, ?_⟩
  set L := ((UniqueFactorizationMonoid.normalizedFactors f).toList.map (fun g => g.natDegree)).foldr Nat.lcm 1
  intro a
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  have hf0 : f ≠ 0 := hf.ne_zero
  have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf0).1 hsq
  have hprod : (UniqueFactorizationMonoid.normalizedFactors f).prod = f := by
    rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hf0, normalize_eq_self_iff_monic hf0 |>.mpr hf]
  have hfin : (UniqueFactorizationMonoid.normalizedFactors f).toFinset.prod id = f := by
    conv_rhs => rw [← hprod]
    simp only [Finset.prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
    simp
  have hdvd : f ∣ p ^ (Fintype.card K ^ L) - p := by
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
      have ig := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
      haveI : Fact (Irreducible g) := ⟨ig⟩
      have hdl : g.natDegree ∣ L := dvd_foldr_lcm (by
        rw [List.mem_map]; exact ⟨g, by simpa using hg, rfl⟩)
      obtain ⟨m, hm⟩ := hdl
      show g ∣ p ^ (Fintype.card K ^ L) - p
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, sub_eq_zero, hm, mul_comm]
      exact adjoinRoot_frob ig _ m
  rw [← map_pow, ← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
  exact hdvd

/-- Elementary inequalities used in the cost estimate. -/
theorem aux_arith {L : ℝ} (hL : 0 ≤ L) :
    (L + 1) * (L + 2) ≤ (L + 2) ^ 2 ∧ L + 1 ≤ (L + 2) ^ 2 ∧ 1 ≤ (L + 2) ^ 2 :=
  ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- (D) Total cost with explicit polylogarithmic factors. With `t = ⌈n ^ (1 / (1 + γ))⌉`, the three cost hypotheses of
`algCost_le` and at most `⌊log₂ n⌋ + 1` levels, the cost is at most
`lam n · n ^ (1 + γ / (1 + γ)) · (C_x 2 ^ γ + C_o + C_f) · (⌊log₂ n⌋ + 2) ^ 2`. -/
theorem total_cost {γ Cx Co Cf : ℝ} {lam : ℕ → ℝ} {ext : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℝ}
    {fac : ℕ → ℝ} (hγ : 0 ≤ γ) (hCx : 0 ≤ Cx) (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : ∀ n, 0 ≤ lam n)
    (hx : ExtractionBound γ Cx lam ext) (ho : OrderFindingBound Co lam ordf) (hf : FactorBound Cf lam fac)
    {n t : ℕ} (hn : 2 ≤ n) (ht : t = ⌈(n : ℝ) ^ (1 / (1 + γ))⌉₊)
    {levels : List (List (List ℕ))} (hD : levels.length ≤ Nat.log 2 n + 1)
    (hv : ∀ lv ∈ levels, ValidLevel n t lv) :
    algCost ext ordf fac n t levels ≤
      lam n * (n : ℝ) ^ (1 + γ / (1 + γ)) * ((Cx * 2 ^ γ + Co + Cf) * ((Nat.log 2 n : ℝ) + 2) ^ 2) := by
  set N : ℝ := (n : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ n)
  have hN0 : 0 < N := by linarith
  set a : ℝ := 1 / (1 + γ) with ha
  have h1γ : 0 < 1 + γ := by linarith
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one h1γ]; linarith
  have hNa1 : 1 ≤ N ^ a := Real.one_le_rpow hN1 ha0.le
  have hNaN : N ^ a ≤ N := by
    calc N ^ a ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 ha1
      _ = N := Real.rpow_one N
  have hNa0 : 0 < N ^ a := by linarith
  have htge : N ^ a ≤ t := by rw [ht]; exact Nat.le_ceil _
  have htle2 : (t : ℝ) ≤ 2 * N ^ a := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ N ^ a)
    rw [ht]; linarith
  have ht1 : 1 ≤ t := by
    have : (1 : ℝ) ≤ t := hNa1.trans htge
    exact_mod_cast this
  have htn : t ≤ n := by
    rw [ht]; exact Nat.ceil_le.2 hNaN
  have hmain := algCost_le hCo hCf hlam hx ho hf ht1 htn hD hv
  have hP1 : N * (N ^ a) ^ γ = N ^ (1 + γ / (1 + γ)) := balance_left hN0 hγ
  have hP2 : N ^ (2 : ℝ) / N ^ a = N ^ (1 + γ / (1 + γ)) := balance_right hN0 hγ
  set P : ℝ := N ^ (1 + γ / (1 + γ)) with hP
  have hP0 : 0 ≤ P := by positivity
  have hq : N / N ^ a * N = P := by
    rw [← hP2]; rw [Real.rpow_two]; ring
  have hq1 : 1 ≤ N / N ^ a := by rw [le_div_iff₀ hNa0]; linarith
  have htpos : (0 : ℝ) < t := by linarith
  have hdiv : (((n / t : ℕ)) : ℝ) ≤ N / N ^ a :=
    (Nat.cast_div_le).trans (div_le_div_of_nonneg_left hN0.le hNa0 htge)
  have hLpos : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  have hell : (ell n t : ℝ) ≤ N / N ^ a * ((Nat.log 2 n : ℝ) + 2) := by
    unfold ell
    push_cast
    have hd0 : (0 : ℝ) ≤ ((n / t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have htg : (t : ℝ) ^ γ ≤ 2 ^ γ * (N ^ a) ^ γ := by
    rw [← Real.mul_rpow (by norm_num) hNa0.le]
    exact Real.rpow_le_rpow htpos.le htle2 hγ
  have hlamn := hlam n
  have hD' : (levels.length : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hD
  refine hmain.trans ?_
  have hT1 : Cx * lam n * N * (t : ℝ) ^ γ ≤ Cx * lam n * 2 ^ γ * P := by
    calc Cx * lam n * N * (t : ℝ) ^ γ ≤ Cx * lam n * N * (2 ^ γ * (N ^ a) ^ γ) :=
          mul_le_mul_of_nonneg_left htg (by positivity)
      _ = Cx * lam n * 2 ^ γ * (N * (N ^ a) ^ γ) := by ring
      _ = _ := by rw [hP1]
  have hT2 : Co * lam n * ell n t * N + Cf * lam n * ((n / t : ℕ) : ℝ) * N ≤
      lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf) := by
    have e1 : Co * lam n * (ell n t : ℝ) * N ≤ Co * lam n * (N / N ^ a * ((Nat.log 2 n : ℝ) + 2)) * N := by
      apply mul_le_mul_of_nonneg_right _ hN0.le
      exact mul_le_mul_of_nonneg_left hell (by positivity)
    have e2 : Cf * lam n * ((n / t : ℕ) : ℝ) * N ≤ Cf * lam n * (N / N ^ a) * N := by
      apply mul_le_mul_of_nonneg_right _ hN0.le
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    have e3 : Co * lam n * (N / N ^ a * ((Nat.log 2 n : ℝ) + 2)) * N + Cf * lam n * (N / N ^ a) * N
        = lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf) := by
      rw [← hq]; ring
    linarith
  have hc : 0 ≤ lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf) := by positivity
  have hT3 : (((Nat.log 2 n + 1 : ℕ)) : ℝ) * (Co * lam n * ell n t * N + Cf * lam n * ((n / t : ℕ) : ℝ) * N) ≤
      ((Nat.log 2 n : ℝ) + 1) * (lam n * P * (Co * ((Nat.log 2 n : ℝ) + 2) + Cf)) := by
    push_cast
    refine mul_le_mul le_rfl hT2 ?_ (by positivity)
    have : 0 ≤ Co * lam n * (ell n t : ℝ) * N + Cf * lam n * ((n / t : ℕ) : ℝ) * N := by positivity
    exact this
  have h2γ : 0 ≤ Cx * 2 ^ γ := by positivity
  set L : ℝ := (Nat.log 2 n : ℝ) with hL
  set u : ℝ := lam n * P with hu
  have hu0 : 0 ≤ u := by positivity
  have k1 : (L + 1) * (Co * (L + 2) + Cf) ≤ (Co + Cf) * (L + 2) ^ 2 := by
    obtain ⟨a1, a2, -⟩ := aux_arith hLpos
    have b1 := mul_le_mul_of_nonneg_left a1 hCo
    have b2 := mul_le_mul_of_nonneg_left a2 hCf
    calc (L + 1) * (Co * (L + 2) + Cf) = Co * ((L + 1) * (L + 2)) + Cf * (L + 1) := by ring
      _ ≤ Co * (L + 2) ^ 2 + Cf * (L + 2) ^ 2 := add_le_add b1 b2
      _ = _ := by ring
  have k2 : Cx * 2 ^ γ ≤ Cx * 2 ^ γ * (L + 2) ^ 2 := by
    obtain ⟨-, -, this⟩ := aux_arith hLpos
    have := mul_le_mul_of_nonneg_left this h2γ
    linarith
  push_cast at hT3
  calc _ ≤ Cx * lam n * 2 ^ γ * P + (L + 1) * (lam n * P * (Co * (L + 2) + Cf)) := by
        have := add_le_add hT1 hT3
        push_cast
        rw [← hN]
        linarith
    _ = u * (Cx * 2 ^ γ + (L + 1) * (Co * (L + 2) + Cf)) := by rw [hu]; ring
    _ ≤ u * ((Cx * 2 ^ γ + Co + Cf) * (L + 2) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hu0
        linarith
    _ = _ := by rw [hu]

/-- The degrees of the normalized irreducible factors of a monic polynomial add up to its degree. -/
theorem natDegree_eq_sum_factors (f : K[X]) (hf : f.Monic) :
    f.natDegree = ((UniqueFactorizationMonoid.normalizedFactors f).toList.map natDegree).sum := by
  have hf0 : f ≠ 0 := hf.ne_zero
  have hprod : (UniqueFactorizationMonoid.normalizedFactors f).prod = f := by
    rw [UniqueFactorizationMonoid.prod_normalizedFactors_eq hf0,
      normalize_eq_self_iff_monic hf0 |>.mpr hf]
  have hmon : ∀ g ∈ UniqueFactorizationMonoid.normalizedFactors f, g.Monic := fun g hg => by
    have h1 := Polynomial.monic_normalize
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg).ne_zero
    rwa [UniqueFactorizationMonoid.normalize_normalized_factor g hg] at h1
  conv_lhs => rw [← hprod]
  rw [natDegree_multiset_prod_of_monic _ hmon]
  conv_lhs => rw [← Multiset.coe_toList (UniqueFactorizationMonoid.normalizedFactors f)]
  simp

/-- `lcmList` is the fold of `Nat.lcm`. -/
theorem lcmList_eq_foldr : ∀ l : List ℕ, lcmList l = l.foldr Nat.lcm 1
  | [] => rfl
  | a :: l => by simp [lcmList, lcmList_eq_foldr l]

/-- The lcm of a list of positive numbers is positive. -/
theorem lcmList_pos : ∀ {l : List ℕ}, (∀ d ∈ l, 0 < d) → 0 < lcmList l
  | [], _ => by simp [lcmList]
  | a :: l, h => by
    simp only [lcmList]
    exact Nat.lcm_pos (h a (by simp)) (lcmList_pos fun d hd => h d (by simp [hd]))

/-- The part of `f` that is cut out by the divisor sets: the gcd of `f` with the product of all
`X ^ (q ^ s) - X ^ (q ^ s')` over `s ∈ S`, `s' ∈ T`, `s ≠ s'`. -/
noncomputable def smallProd (K : Type*) [Field K] [Fintype K] (S T : Finset ℕ) : K[X] :=
  ∏ x ∈ (S ×ˢ T).filter (fun x => x.1 ≠ x.2),
    (X ^ (Fintype.card K ^ x.1) - X ^ (Fintype.card K ^ x.2))

/-- Each factor `X ^ (q ^ s) - X ^ (q ^ s')` with `s ∈ S`, `s' ∈ T`, `s ≠ s'` divides the product. -/
theorem dvd_smallProd {S T : Finset ℕ} {s s' : ℕ} (hs : s ∈ S) (hs' : s' ∈ T) (hne : s ≠ s') :
    (X ^ (Fintype.card K ^ s) - X ^ (Fintype.card K ^ s') : K[X]) ∣ smallProd K S T := by
  have hm : (s, s') ∈ (S ×ˢ T).filter (fun x : ℕ × ℕ => x.1 ≠ x.2) := by
    simp [Finset.mem_filter, Finset.mem_product, hs, hs', hne]
  have := Finset.dvd_prod_of_mem (fun x : ℕ × ℕ => (X ^ (Fintype.card K ^ x.1) - X ^ (Fintype.card K ^ x.2) : K[X])) hm
  exact this

/-- The part of `f` cut out by the divisor sets `S` and `T`. -/
noncomputable def smallPart (f : K[X]) (S T : Finset ℕ) : K[X] :=
  gcd f (smallProd K S T)

/-- The small part is monic when `f` is. -/
theorem smallPart_monic (f : K[X]) (hf : f.Monic) (S T : Finset ℕ) : (smallPart f S T).Monic := by
  have h0 : smallPart f S T ≠ 0 := by
    intro h
    have := (gcd_eq_zero_iff _ _).1 h
    exact hf.ne_zero this.1
  have hn : normalize (smallPart f S T) = smallPart f S T := normalize_gcd _ _
  exact (normalize_eq_self_iff_monic h0).1 hn

theorem smallPart_dvd (f : K[X]) (S T : Finset ℕ) : smallPart f S T ∣ f := gcd_dvd_left _ _

/-- (C') Every irreducible factor of `f` of degree at most `t` divides the small part, provided the covering condition
holds for the sets `S` and `T`. -/
theorem small_factor_in_smallPart (f : K[X]) (t : ℕ) (S T : Finset ℕ)
    (hcov : DivisorCover t (S.image (fun s : ℕ => (s : ℤ))) (T.image (fun s : ℕ => (s : ℤ))))
    (p : K[X]) (hp : Irreducible p) (hpf : p ∣ f) (hpt : p.natDegree ≤ t) :
    p ∣ smallPart f S T := by
  obtain ⟨zs, hzs, zs', hzs', hne, hd⟩ := hcov p.natDegree hp.natDegree_pos hpt
  obtain ⟨s, hs, hsz⟩ := Finset.mem_image.1 hzs
  obtain ⟨s', hs', hsz'⟩ := Finset.mem_image.1 hzs'
  subst hsz hsz'
  unfold smallPart
  refine dvd_gcd hpf ?_
  have hne' : s ≠ s' := fun h => hne (congrArg (Nat.cast : ℕ → ℤ) h)
  exact (small_factor_divides p hp s s' hd).trans (dvd_smallProd hs hs' hne')

/-- (E) Correctness of the composition. Let `f = g h` be monic and squarefree of degree at most `n`, where `g` is monic and
contains every irreducible factor of `f` of degree at most `t`. Then `h` is monic and squarefree, all its irreducible
factors have degree greater than `t`, it has at most `n / t` of them, and with `L` the lcm of their degrees one has
`L < 2 ^ ell n t` and `a ^ (q ^ L) = a` for all `a` in `K[X]/(h)`; so the Frobenius order of every element divides `L`
and `ell n t` bits suffice for order finding. -/
theorem rest_correct (f g h : K[X]) (hf : f.Monic) (hsq : Squarefree f) (hg : g.Monic) (hfgh : f = g * h)
    {n t : ℕ} (ht : 0 < t) (hdeg : f.natDegree ≤ n)
    (hcont : ∀ p : K[X], Irreducible p → p ∣ f → p.natDegree ≤ t → p ∣ g) :
    h.Monic ∧ Squarefree h ∧ (∀ p : K[X], Irreducible p → p ∣ h → t < p.natDegree) ∧
    (UniqueFactorizationMonoid.normalizedFactors h).card ≤ n / t ∧
    ∃ L : ℕ, L < 2 ^ ell n t ∧ 0 < L ∧ ∀ a : AdjoinRoot h, a ^ (Fintype.card K ^ L) = a := by
  have hh : h.Monic := Monic.of_mul_monic_left hg (hfgh ▸ hf)
  have hhf : h ∣ f := ⟨g, by rw [hfgh, mul_comm]⟩
  have hsqh : Squarefree h := hsq.squarefree_of_dvd hhf
  have hbig : ∀ p : K[X], Irreducible p → p ∣ h → t < p.natDegree := by
    intro p hp hph
    by_contra hle
    rw [not_lt] at hle
    have hpg := hcont p hp (hph.trans hhf) hle
    have : IsUnit p := hsq p (hfgh ▸ mul_dvd_mul hpg hph)
    exact hp.not_isUnit this
  have hcard := few_factors h hh hsqh t ht hbig
  have hhn : h.natDegree ≤ n := (Polynomial.natDegree_le_of_dvd hhf hf.ne_zero).trans hdeg
  refine ⟨hh, hsqh, hbig, (Nat.le_div_iff_mul_le ht).2 (hcard.trans hhn), ?_⟩
  obtain ⟨L, hL, hall⟩ := frobenius_order_dvd_lcm h hh hsqh 0
  set ds := ((UniqueFactorizationMonoid.normalizedFactors h).toList.map natDegree) with hds
  have hdsbig : ∀ d ∈ ds, t < d := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors h := by simpa using hp
    exact hbig p (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp')
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp')
  have hsum : ds.sum ≤ n := by rw [← natDegree_eq_sum_factors h hh]; exact hhn
  have hlt := lcmList_lt_two_pow ht hdsbig hsum
  rw [lcmList_eq_foldr, ← hL] at hlt
  refine ⟨L, hlt, ?_, hall⟩
  rw [hL, ← lcmList_eq_foldr]
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => lt_of_le_of_lt (Nat.zero_le t) (hdsbig d hd)
  exact lcmList_pos hpos

/-- (F) Correctness of the reduction. If the covering condition holds, the small part `g` of `f` contains every irreducible
factor of degree at most `t`, and the rest `h = f / g` has only irreducible factors of degree greater than `t`, at most
`n / t` of them; the Frobenius map of `K[X]/(h)` has `a ^ (q ^ L) = a` for an `L` below `2 ^ ell n t`. -/
theorem reduction_correct (f : K[X]) (hf : f.Monic) (hsq : Squarefree f) {n t : ℕ} (ht : 0 < t)
    (hdeg : f.natDegree ≤ n) (S T : Finset ℕ)
    (hcov : DivisorCover t (S.image (fun s : ℕ => (s : ℤ))) (T.image (fun s : ℕ => (s : ℤ)))) :
    ∃ h : K[X], f = smallPart f S T * h ∧ h.Monic ∧ Squarefree h ∧
      (∀ p : K[X], Irreducible p → p ∣ h → t < p.natDegree) ∧
      (UniqueFactorizationMonoid.normalizedFactors h).card ≤ n / t ∧
      ∃ L : ℕ, L < 2 ^ ell n t ∧ 0 < L ∧ ∀ a : AdjoinRoot h, a ^ (Fintype.card K ^ L) = a := by
  obtain ⟨h, hh⟩ := smallPart_dvd f S T
  exact ⟨h, hh, rest_correct f _ h hf hsq (smallPart_monic f hf S T) hh ht hdeg
    (fun p hp hpf hpt => small_factor_in_smallPart f t S T hcov p hp hpf hpt)⟩

/-! ## Non-vacuity -/

/-- The hypothesis on the degrees in `few_factors` is needed: `f = X` has one irreducible factor of degree `1`, so the
conclusion fails for `t = 2`. -/
theorem few_factors_needs_hbig : ¬ ((UniqueFactorizationMonoid.normalizedFactors (X : (ZMod 2)[X])).card * 2 ≤
    (X : (ZMod 2)[X]).natDegree) := by
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_X),
    normalize_eq_self_iff_monic X_ne_zero |>.mpr monic_X]
  simp

/-- Instance with a nontrivial small part: `f = X` over `F_2`, `t = 1`, `g = X`, `h = 1`. All hypotheses of `rest_correct`
hold, `g ≠ 1`, and the conclusion holds. -/
theorem rest_correct_content_small :
    (X : (ZMod 2)[X]).Monic ∧ Squarefree (X : (ZMod 2)[X]) ∧ (X : (ZMod 2)[X]) ≠ 1 ∧
    (∀ p : (ZMod 2)[X], Irreducible p → p ∣ X → p.natDegree ≤ 1 → p ∣ X) ∧
    ((1 : (ZMod 2)[X]).Monic ∧ Squarefree (1 : (ZMod 2)[X]) ∧
      (∀ p : (ZMod 2)[X], Irreducible p → p ∣ 1 → 1 < p.natDegree) ∧
      (UniqueFactorizationMonoid.normalizedFactors (1 : (ZMod 2)[X])).card ≤ 1 / 1 ∧
      ∃ L : ℕ, L < 2 ^ ell 1 1 ∧ 0 < L ∧ ∀ a : AdjoinRoot (1 : (ZMod 2)[X]), a ^ (Fintype.card (ZMod 2) ^ L) = a) := by
  have hsqX : Squarefree (X : (ZMod 2)[X]) := irreducible_X.squarefree
  refine ⟨monic_X, hsqX, fun h => by simpa using congrArg natDegree h, fun p _ h _ => h, ?_⟩
  have := rest_correct (X : (ZMod 2)[X]) X 1 monic_X hsqX monic_X (by simp) (n := 1) (t := 1) one_pos
    (by simp) (fun p _ h _ => h)
  exact this

/-- The small part of `X` over `F_2` for `S = {2}`, `T = {1}`, `t = 1` is divisible by `X`, so it is not a unit: the
covering condition produces a nontrivial `g`. -/
theorem smallPart_content :
    DivisorCover 1 ((({2} : Finset ℕ)).image (fun s : ℕ => (s : ℤ))) ((({1} : Finset ℕ)).image (fun s : ℕ => (s : ℤ))) ∧
    (X : (ZMod 2)[X]) ∣ smallPart (X : (ZMod 2)[X]) {2} {1} ∧
    ¬ IsUnit (smallPart (X : (ZMod 2)[X]) {2} {1}) := by
  have hcov : DivisorCover 1 ((({2} : Finset ℕ)).image (fun s : ℕ => (s : ℤ))) ((({1} : Finset ℕ)).image (fun s : ℕ => (s : ℤ))) := by
    intro d hd hd1
    refine ⟨2, by simp, 1, by simp, by norm_num, ?_⟩
    have : d = 1 := by omega
    subst this; simp
  have hdvd := small_factor_in_smallPart (X : (ZMod 2)[X]) 1 {2} {1} hcov X irreducible_X dvd_rfl (by simp)
  refine ⟨hcov, hdvd, fun hu => ?_⟩
  exact irreducible_X.not_isUnit (isUnit_of_dvd_unit hdvd hu)

/-- Instance with a nontrivial rest: `f = X ^ 2 + X + 1` over `F_2` is irreducible, so for `t = 1` the small part is trivial
and `h = f` has one irreducible factor of degree `2 > 1`. -/
theorem rest_correct_content_rest :
    let f : (ZMod 2)[X] := X ^ 2 + X + 1
    f.Monic ∧ Squarefree f ∧ Irreducible f ∧ f.natDegree = 2 ∧
    (UniqueFactorizationMonoid.normalizedFactors f).card = 1 := by
  intro f
  have hmon : f.Monic := by
    unfold f; monicity!
  have hdeg : f.natDegree = 2 := by
    unfold f; compute_degree!
  have hirr : Irreducible f := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; simp
    · intro x
      unfold f
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one]
      revert x; decide
  refine ⟨hmon, hirr.squarefree, hirr, hdeg, ?_⟩
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr]
  simp

/-- **Theorem 1 (reduction).** Correctness and cost of the reduction for `t = ⌈n ^ (1 / (1 + γ))⌉`. Part one: the small part
`g` contains every irreducible factor of degree at most `t` and the rest `h` has at most `n / t` factors, all of degree
greater than `t`, with `a ^ (q ^ L) = a` on `K[X]/(h)` for an `L < 2 ^ ell n t`. Part two: under the cost hypotheses of
the file (small-degree extraction with exponent `γ`, order finding, factorization of the order) and a recursion of at most
`⌊log₂ n⌋ + 1` levels, the total cost is at most
`lam n · n ^ (1 + γ / (1 + γ)) · (C_x 2 ^ γ + C_o + C_f) · (⌊log₂ n⌋ + 2) ^ 2`. -/
theorem theorem1 {γ Cx Co Cf : ℝ} {lam : ℕ → ℝ} {ext : ℕ → ℕ → ℝ} {ordf : ℕ → ℕ → ℝ} {fac : ℕ → ℝ}
    (hγ : 0 ≤ γ) (hCx : 0 ≤ Cx) (hCo : 0 ≤ Co) (hCf : 0 ≤ Cf) (hlam : ∀ n, 0 ≤ lam n)
    (hx : ExtractionBound γ Cx lam ext) (ho : OrderFindingBound Co lam ordf) (hfb : FactorBound Cf lam fac)
    (f : K[X]) (hf : f.Monic) (hsq : Squarefree f) {n t : ℕ} (hn : 2 ≤ n) (hdeg : f.natDegree ≤ n)
    (ht : t = ⌈(n : ℝ) ^ (1 / (1 + γ))⌉₊) (S T : Finset ℕ)
    (hcov : DivisorCover t (S.image (fun s : ℕ => (s : ℤ))) (T.image (fun s : ℕ => (s : ℤ))))
    {levels : List (List (List ℕ))} (hD : levels.length ≤ Nat.log 2 n + 1)
    (hv : ∀ lv ∈ levels, ValidLevel n t lv) :
    (∃ h : K[X], f = smallPart f S T * h ∧ h.Monic ∧ Squarefree h ∧
      (∀ p : K[X], Irreducible p → p ∣ h → t < p.natDegree) ∧
      (UniqueFactorizationMonoid.normalizedFactors h).card ≤ n / t ∧
      ∃ L : ℕ, L < 2 ^ ell n t ∧ 0 < L ∧ ∀ a : AdjoinRoot h, a ^ (Fintype.card K ^ L) = a) ∧
    algCost ext ordf fac n t levels ≤
      lam n * (n : ℝ) ^ (1 + γ / (1 + γ)) * ((Cx * 2 ^ γ + Co + Cf) * ((Nat.log 2 n : ℝ) + 2) ^ 2) := by
  have htpos : 0 < t := by
    rw [ht]
    apply Nat.ceil_pos.2
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  exact ⟨reduction_correct f hf hsq htpos hdeg S T hcov,
    total_cost hγ hCx hCo hCf hlam hx ho hfb hn ht hD hv⟩

/-- Non-vacuity of the cost part of `theorem1`: `γ = 1`, `n = 4`, `t = 2`, one level with one node of degree `3`, and the
cost functions equal to their bounds. -/
theorem theorem1_cost_content :
    ∃ (n t : ℕ) (levels : List (List (List ℕ))), 2 ≤ n ∧ t = ⌈(n : ℝ) ^ (1 / (1 + (1 : ℝ)))⌉₊ ∧
      levels.length ≤ Nat.log 2 n + 1 ∧ (∀ lv ∈ levels, ValidLevel n t lv) ∧
      ExtractionBound 1 1 (fun _ => 1) (fun n t => (n : ℝ) * (t : ℝ) ^ (1 : ℝ)) ∧
      OrderFindingBound 1 (fun _ => 1) (fun ℓ m => (ℓ : ℝ) * m) ∧
      FactorBound 1 (fun _ => 1) (fun n => (n : ℝ)) := by
  have h4 : (4 : ℝ) ^ (1 / (1 + (1 : ℝ))) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hs := hyps_hold 1
  refine ⟨4, 2, [[List.replicate (4 / (2 + 1)) (2 + 1)]], by norm_num, ?_, ?_, ?_, hs.1, hs.2.1, hs.2.2⟩
  · rw [Nat.cast_ofNat, h4]; simp
  · simp [Nat.log]
  · intro lv hlv
    simp only [List.mem_singleton] at hlv
    subst hlv
    exact validLevel_exists (by norm_num)

#print axioms few_factors
#print axioms frobenius_order_dvd_lcm
#print axioms small_factor_divides
#print axioms total_cost
#print axioms rest_correct
#print axioms reduction_correct
#print axioms theorem1
#print axioms rest_correct_content_small
#print axioms rest_correct_content_rest
#print axioms smallPart_content
#print axioms theorem1_cost_content
#print axioms few_factors_needs_hbig

end PolyFactor
