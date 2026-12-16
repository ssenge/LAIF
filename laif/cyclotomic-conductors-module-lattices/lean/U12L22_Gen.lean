import Mathlib
import CycA
import U12L22_Setup
import U12L22_Det
import U12L22_Ring
import U12L22_Mod

/-!
# Lemma 22: generators modulo a prime

For a prime `ℓ`, the localization of `R` at the integers prime to `ℓ` is a principal ideal domain, so the
localization of `M` is free; clearing denominators gives at most `k` elements of `M` that generate `M/ℓM`.
-/

open Polynomial

namespace U12L22

noncomputable section

variable {L : CycA.EucLat} {c k : ℕ} [NeZero c]

section loc

variable (c) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- The prime ideal `(ℓ)` of `Z`. -/
abbrev pIdeal : Ideal ℤ := Ideal.span {(ℓ : ℤ)}

lemma pIdeal_prime : (pIdeal ℓ).IsPrime := by
  rw [Ideal.span_singleton_prime (by exact_mod_cast hℓ.out.ne_zero)]
  exact Nat.prime_iff_prime_int.mp hℓ.out

lemma pIdeal_ne_bot : pIdeal ℓ ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hℓ.out.ne_zero

/-- The integers prime to `ℓ`, inside `R`. -/
abbrev Tm : Submonoid (Rc c) := Algebra.algebraMapSubmonoid (Rc c) (pIdeal ℓ).primeCompl

/-- `R` localized at the integers prime to `ℓ`. -/
abbrev Sp := Localization (Tm c ℓ)

lemma Tm_le : Tm c ℓ ≤ nonZeroDivisors (Rc c) :=
  map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
    (pIdeal ℓ).primeCompl_le_nonZeroDivisors

instance : IsDedekindDomain (Sp c ℓ) := IsLocalization.isDedekindDomain (Rc c) (Tm_le c ℓ) _

instance : IsPrincipalIdealRing (Sp c ℓ) :=
  haveI := pIdeal_prime ℓ
  IsDedekindDomain.isPrincipalIdealRing_localization_over_prime (R := ℤ) (Rc c) (pIdeal ℓ) (pIdeal_ne_bot ℓ)

end loc

section modloc

variable (M : CycA.ModLat L c k) (ℓ : ℕ) [Fact ℓ.Prime]

/-- `M` localized at the integers prime to `ℓ`. -/
abbrev Nl := LocalizedModule (Tm c ℓ) (RMod M)

/-- The localization map. -/
abbrev locMap : RMod M →ₗ[Rc c] Nl M ℓ := LocalizedModule.mkLinearMap (Tm c ℓ) (RMod M)

/-- A basis of the localized module whose members are images of elements of `M`. -/
lemma exists_basis_loc : ∃ (m : Module.Free.ChooseBasisIndex (Sp c ℓ) (Nl M ℓ) → RMod M)
    (b : Module.Basis (Module.Free.ChooseBasisIndex (Sp c ℓ) (Nl M ℓ)) (Sp c ℓ) (Nl M ℓ)),
    ∀ i, b i = locMap M ℓ (m i) := by
  let b0 := Module.Free.chooseBasis (Sp c ℓ) (Nl M ℓ)
  have hs : ∀ i, ∃ x : RMod M × Tm c ℓ, x.2 • b0 i = locMap M ℓ x.1 :=
    fun i => IsLocalizedModule.surj (Tm c ℓ) (locMap M ℓ) (b0 i)
  choose x hx using hs
  refine ⟨fun i => (x i).1, b0.unitsSMul fun i => (IsLocalization.map_units (Sp c ℓ) (x i).2).unit,
    fun i => ?_⟩
  rw [Module.Basis.unitsSMul_apply, ← hx i]
  show (algebraMap (Rc c) (Sp c ℓ) (x i).2) • b0 i = (x i).2 • b0 i
  rw [algebraMap_smul]
  rfl

/-- The elements `m i` generate `M` modulo `ℓ`. -/
lemma gen_of_basis {ι : Type} [Fintype ι] (m : ι → RMod M)
    (b : Module.Basis ι (Sp c ℓ) (Nl M ℓ)) (hb : ∀ i, b i = locMap M ℓ (m i)) (x : RMod M) :
    x ∈ Submodule.span (Rc c) (Set.range m) ⊔ (qIdeal c ℓ • (⊤ : Submodule (Rc c) (RMod M))) := by
  classical
  have hrepr : locMap M ℓ x = ∑ i, b.repr (locMap M ℓ x) i • b i := (b.sum_repr _).symm
  obtain ⟨w, hw⟩ := IsLocalization.exist_integer_multiples_of_finite (Tm c ℓ)
    (fun i => b.repr (locMap M ℓ x) i)
  choose a ha using hw
  have h1 : locMap M ℓ (∑ i, a i • m i) = locMap M ℓ ((w : Rc c) • x) := by
    rw [map_smul, map_sum]
    conv_rhs => rw [hrepr, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← hb i, ← smul_assoc, ← ha i, algebraMap_smul]
  obtain ⟨v, hv⟩ := (IsLocalizedModule.eq_iff_exists (Tm c ℓ) (locMap M ℓ)).1 h1
  have hv0 : (v : Rc c) ≠ 0 := nonZeroDivisors.ne_zero (Tm_le c ℓ v.2)
  have h2 : (w : Rc c) • x = ∑ i, a i • m i :=
    (smul_right_injective (RMod M) hv0 hv).symm
  obtain ⟨t, ht, htw⟩ := Submonoid.mem_map.1 w.2
  have h3 : (t : ℤ) • x = ∑ i, a i • m i := by
    rw [← h2, ← htw, algebraMap_smul]
  have hcop : IsCoprime (ℓ : ℤ) t := by
    have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    refine (Irreducible.coprime_iff_not_dvd hp.irreducible).2 fun hd => ht ?_
    exact Ideal.mem_span_singleton.2 hd
  obtain ⟨α, β, hαβ⟩ := hcop
  have hx : x = (ℓ : ℤ) • (α • x) + β • ((t : ℤ) • x) := by
    have h5 : (ℓ : ℤ) * α + β * t = 1 := by linarith
    rw [smul_smul, smul_smul, ← add_smul, h5, one_smul]
  rw [hx]
  rw [add_comm]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [h3]
    refine Submodule.smul_of_tower_mem _ β (Submodule.sum_mem _ fun i _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact (mem_qsmul_iff M ℓ _).2 ⟨α • x, rfl⟩

lemma finrank_Rc : Module.finrank ℤ (Rc c) = Nat.totient c := by
  rw [(AdjoinRoot.powerBasis' (cyclotomic.monic c ℤ)).finrank, AdjoinRoot.powerBasis'_dim,
    natDegree_cyclotomic]

/-- At most `k` elements are needed. -/
lemma card_le {ι : Type} [Fintype ι] (m : ι → RMod M)
    (b : Module.Basis ι (Sp c ℓ) (Nl M ℓ)) (hb : ∀ i, b i = locMap M ℓ (m i)) :
    Fintype.card ι ≤ k := by
  classical
  let φ : (ι → Rc c) →ₗ[ℤ] RMod M := (Fintype.linearCombination (Rc c) m).restrictScalars ℤ
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h1 : ∑ i, a i • m i = 0 := ha
    have h2 : ∑ i, algebraMap (Rc c) (Sp c ℓ) (a i) • b i = 0 := by
      have := congrArg (locMap M ℓ) h1
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hb i, algebraMap_smul]
    funext i
    have h3 := Fintype.linearIndependent_iff.1 b.linearIndependent _ h2 i
    refine (IsLocalization.injective (Sp c ℓ) (Tm_le c ℓ)) ?_
    simpa using h3
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have hn : 0 < Nat.totient c := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c))
  have h4 : Module.finrank ℤ (ι → Rc c) = Fintype.card ι * Nat.totient c := by
    rw [Module.finrank_pi_fintype]; simp [finrank_Rc]
  have h5 : Module.finrank ℤ (RMod M) = k * Nat.totient c := M.rank
  rw [h4, h5] at hle
  exact Nat.le_of_mul_le_mul_right hle hn

/-- For a prime `ℓ` there are `k` elements of `M` that generate `M/ℓM` over `R`. -/
theorem exists_gen_prime : ∃ g : Fin k → L.Λ,
    Submodule.span (Rc c) (Set.range fun i => toR M (g i)) ⊔
      (qIdeal c ℓ • (⊤ : Submodule (Rc c) (RMod M))) = ⊤ := by
  classical
  obtain ⟨m, b, hb⟩ := exists_basis_loc M ℓ
  have hcard := card_le M ℓ m b hb
  let e : Module.Free.ChooseBasisIndex (Sp c ℓ) (Nl M ℓ) ↪ Fin k :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨fun j => if h : ∃ i, e i = j then (m h.choose : L.Λ) else 0, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hle : Submodule.span (Rc c) (Set.range m) ≤ Submodule.span (Rc c) (Set.range fun i => toR M
      ((fun j : Fin k => if h : ∃ i, e i = j then (m h.choose : L.Λ) else 0) i)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨e i, ?_⟩
    have h : ∃ i', e i' = e i := ⟨i, rfl⟩
    simp only [h, dif_pos]
    have := e.injective h.choose_spec
    rw [this]
  exact sup_le_sup_right hle _ (gen_of_basis M ℓ m b hb x)

end modloc

section general

variable (M : CycA.ModLat L c k)

/-- `qM` is closed under the integer multiples of `q`. -/
lemma smul_mem_q (q : ℕ) (n : ℤ) (hn : (q : ℤ) ∣ n) (x : RMod M) :
    n • x ∈ qIdeal c q • (⊤ : Submodule (Rc c) (RMod M)) := by
  obtain ⟨d, rfl⟩ := hn
  exact (mem_qsmul_iff M q _).2 ⟨d • x, by rw [smul_smul]⟩

/-- If `N + aM = ⊤` and `N + bM = ⊤` then `N + abM = ⊤`. -/
lemma sup_mul (N : Submodule (Rc c) (RMod M)) (a b : ℕ)
    (ha : N ⊔ (qIdeal c a • (⊤ : Submodule (Rc c) (RMod M))) = ⊤)
    (hb : N ⊔ (qIdeal c b • (⊤ : Submodule (Rc c) (RMod M))) = ⊤) :
    N ⊔ (qIdeal c (a * b) • (⊤ : Submodule (Rc c) (RMod M))) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ N ⊔ (qIdeal c a • (⊤ : Submodule (Rc c) (RMod M))) := by rw [ha]; trivial
  obtain ⟨n, hn, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨z, rfl⟩ := (mem_qsmul_iff M a w).1 hw
  have hz : z ∈ N ⊔ (qIdeal c b • (⊤ : Submodule (Rc c) (RMod M))) := by rw [hb]; trivial
  obtain ⟨n', hn', w', hw', rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨z', rfl⟩ := (mem_qsmul_iff M b w').1 hw'
  refine Submodule.mem_sup.2 ⟨n + (a : ℤ) • n', N.add_mem hn ?_, ((a * b : ℕ) : ℤ) • z', ?_, ?_⟩
  · exact Submodule.smul_of_tower_mem _ _ hn'
  · exact (mem_qsmul_iff M (a * b) _).2 ⟨z', rfl⟩
  · simp only [smul_add, smul_smul, ← Nat.cast_mul]
    simp [natCast_zsmul, add_assoc]

/-- `N + qM = ⊤` follows from the same for the primes dividing `q`. -/
lemma sup_of_primes (N : Submodule (Rc c) (RMod M)) (q : ℕ) (hq : q ≠ 0)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q → N ⊔ (qIdeal c ℓ • (⊤ : Submodule (Rc c) (RMod M))) = ⊤) :
    N ⊔ (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M))) = ⊤ := by
  induction q using Nat.recOnMul with
  | zero => exact absurd rfl hq
  | one =>
    have : qIdeal c 1 = ⊤ := by simp [qIdeal]
    simp [this]
  | prime p hp => exact h p hp dvd_rfl
  | mul a b iha ihb =>
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hq
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hq
    exact sup_mul M N a b (iha ha0 fun ℓ hℓ hd => h ℓ hℓ (hd.mul_right b))
      (ihb hb0 fun ℓ hℓ hd => h ℓ hℓ (hd.mul_left a))

/-- Integers that are `1` modulo `ℓ` and `0` modulo the other primes of `s`. -/
lemma exists_idem (s : Finset ℕ) (hs : ∀ ℓ ∈ s, ℓ.Prime) (ℓ : ℕ) (hℓ : ℓ ∈ s) :
    ∃ e : ℤ, (ℓ : ℤ) ∣ e - 1 ∧ ∀ ℓ' ∈ s, ℓ' ≠ ℓ → (ℓ' : ℤ) ∣ e := by
  classical
  have hcop : Nat.Coprime ℓ (∏ ℓ' ∈ s.erase ℓ, ℓ') := by
    refine Nat.Coprime.prod_right fun ℓ' hℓ' => ?_
    rw [Finset.mem_erase] at hℓ'
    exact (Nat.coprime_primes (hs ℓ hℓ) (hs ℓ' hℓ'.2)).2 (Ne.symm hℓ'.1)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
  refine ⟨v * ((∏ ℓ' ∈ s.erase ℓ, ℓ' : ℕ) : ℤ), ⟨-u, by linarith⟩, fun ℓ' hℓ' hne => ?_⟩
  refine Dvd.dvd.mul_left ?_ v
  exact Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hne, hℓ'⟩))

/-- For every `q ≠ 0` there are `k` elements of `M` that generate `M/qM` over `R`. -/
theorem exists_gen (q : ℕ) (hq : q ≠ 0) : ∃ g : Fin k → L.Λ,
    Submodule.span (Rc c) (Set.range fun i => toR M (g i)) ⊔
      (qIdeal c q • (⊤ : Submodule (Rc c) (RMod M))) = ⊤ := by
  classical
  have hG : ∀ ℓ : ℕ, ∃ G : Fin k → L.Λ, ℓ.Prime →
      Submodule.span (Rc c) (Set.range fun i => toR M (G i)) ⊔
        (qIdeal c ℓ • (⊤ : Submodule (Rc c) (RMod M))) = ⊤ := fun ℓ => by
    by_cases h : ℓ.Prime
    · haveI := Fact.mk h
      obtain ⟨G, hG⟩ := exists_gen_prime M ℓ
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hGp using hG
  set s := q.primeFactors with hs
  have hsp : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ
  have he : ∀ ℓ : ℕ, ∃ e : ℤ, ℓ ∈ s → ((ℓ : ℤ) ∣ e - 1 ∧ ∀ ℓ' ∈ s, ℓ' ≠ ℓ → (ℓ' : ℤ) ∣ e) := fun ℓ => by
    by_cases h : ℓ ∈ s
    · obtain ⟨e, he⟩ := exists_idem s hsp ℓ h
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose e he using he
  let y : Fin k → L.Λ := fun i => ∑ ℓ ∈ s, e ℓ • (G ℓ i)
  refine ⟨y, ?_⟩
  refine sup_of_primes M _ q hq fun ℓ0 hℓ0 hd => ?_
  have hmem : ℓ0 ∈ s := Nat.mem_primeFactors.2 ⟨hℓ0, hd, hq⟩
  have hdiff : ∀ i, toR M (y i) - toR M (G ℓ0 i) ∈ qIdeal c ℓ0 • (⊤ : Submodule (Rc c) (RMod M)) := by
    intro i
    have h1 : toR M (y i) - toR M (G ℓ0 i) =
        ∑ ℓ ∈ s, (e ℓ - if ℓ = ℓ0 then 1 else 0) • toR M (G ℓ i) := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq' s ℓ0, if_pos hmem]
      rfl
    rw [h1]
    refine Submodule.sum_mem _ fun ℓ hℓ => smul_mem_q M ℓ0 _ ?_ _
    by_cases h : ℓ = ℓ0
    · subst h; simpa using (he ℓ hℓ).1
    · simpa [h] using (he ℓ hℓ).2 ℓ0 hmem (Ne.symm h)
  have hle : Submodule.span (Rc c) (Set.range fun i => toR M (G ℓ0 i)) ≤
      Submodule.span (Rc c) (Set.range fun i => toR M (y i)) ⊔
        (qIdeal c ℓ0 • (⊤ : Submodule (Rc c) (RMod M))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have : toR M (G ℓ0 i) = toR M (y i) - (toR M (y i) - toR M (G ℓ0 i)) := by abel
    show toR M (G ℓ0 i) ∈ _
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.mem_sup_right (hdiff i))
  exact eq_top_iff.2 ((le_of_eq (hGp ℓ0 hℓ0).symm).trans (sup_le hle le_sup_right))

end general

end

end U12L22