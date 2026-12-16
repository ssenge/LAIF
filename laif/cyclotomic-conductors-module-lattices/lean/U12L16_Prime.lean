import U12L16_Basis
/-! # The prime of `O_F` above `p`

`𝔭 = p O_F + Σ_i (η_i - f) O_F` is a proper ideal of `O_F`, hence (as `O_F = Z + 𝔭`) maximal with
residue field `F_p`.  Every prime ideal of `O_F` containing `p` equals `𝔭`. -/
open Classical CycD NumberField Matrix

namespace U12L16

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
  [NumberField K]

/-- The ideal `𝔭 = p O_F + Σ_i (η_i - f) O_F`. -/
noncomputable def primeIdeal (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ)
    (N : ℕ) : Ideal (𝓞 (Ffix p (K := K) H)) :=
  Ideal.span (insert (p : 𝓞 (Ffix p (K := K) H))
    (Set.range fun i : Fin N => etaO p ζ hζ g H i - ((Nat.card H : ℤ) : 𝓞 (Ffix p (K := K) H))))

/-- The inclusion `O_F → O_K`. -/
noncomputable def incl (H : Subgroup (ZMod p)ˣ) : 𝓞 (Ffix p (K := K) H) →+* 𝓞 K :=
  RingOfIntegers.mapRingHom (algebraMap (Ffix p (K := K) H) K)

/-- The image of `η_i - f` in `O_K` is a sum of the elements `ζ^a - 1`. -/
lemma incl_eta_sub (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) :
    incl p H (etaO p ζ hζ g H i - ((Nat.card H : ℤ) : 𝓞 (Ffix p (K := K) H))) =
      ∑ h : H, (hζ.toInteger ^ ((((g ^ i * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p)).val) - 1) := by
  apply RingOfIntegers.ext
  rw [map_sub, map_intCast]
  simp only [incl]
  push_cast
  change eta p ζ g H i - ((Nat.card H : ℕ) : K) = _
  unfold eta eZ
  rw [Finset.sum_sub_distrib]
  simp [Nat.card_eq_fintype_card]
  rfl


/-- Lemma 16(c): `𝔭` is maximal with residue field `F_p`, and it is the only prime ideal of `O_F`
containing `p`. -/
theorem prime_over_p (ζ : K) (hζ : IsPrimitiveRoot ζ p) (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ)
    (B : Module.Basis (Fin N) ℤ (𝓞 (Ffix p (K := K) H)))
    (hB : ∀ i : Fin N, B i = etaO p ζ hζ g H i) :
    (primeIdeal p ζ hζ g H N).IsMaximal ∧
      Nonempty ((𝓞 (Ffix p (K := K) H) ⧸ primeIdeal p ζ hζ g H N) ≃+* ZMod p) ∧
      ∀ Q : Ideal (𝓞 (Ffix p (K := K) H)), Q.IsPrime → (p : 𝓞 (Ffix p (K := K) H)) ∈ Q →
        Q = primeIdeal p ζ hζ g H N := by
  have hprime : Prime (hζ.toInteger - 1) := hζ.zeta_sub_one_prime'
  set P : Ideal (𝓞 K) := Ideal.span {hζ.toInteger - 1} with hPdef
  have hPprime : P.IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have hpP : (p : 𝓞 K) ∈ P := by
    have := (IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' p hζ (n := (p : ℤ))).2 dvd_rfl
    rw [hPdef, Ideal.mem_span_singleton]
    simpa using this
  set I : Ideal (𝓞 (Ffix p (K := K) H)) := P.comap (incl p H) with hIdef
  have hItop : I ≠ ⊤ := by
    intro h
    have : (1 : 𝓞 (Ffix p (K := K) H)) ∈ I := h ▸ Submodule.mem_top
    rw [hIdef, Ideal.mem_comap, map_one] at this
    exact hPprime.ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hle : primeIdeal p ζ hζ g H N ≤ I := by
    unfold primeIdeal
    rw [Ideal.span_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, hIdef, Ideal.mem_comap, map_natCast]; exact hpP
    · rw [SetLike.mem_coe, hIdef, Ideal.mem_comap, incl_eta_sub p ζ hζ g H i]
      refine Ideal.sum_mem _ (fun h _ => ?_)
      rw [hPdef, Ideal.mem_span_singleton]
      exact sub_one_dvd_pow_sub_one _ _
  have hne : primeIdeal p ζ hζ g H N ≠ ⊤ := fun h => hItop (top_le_iff.1 (h ▸ hle))
  have hspan : ∀ x : 𝓞 (Ffix p (K := K) H), ∃ c : Fin N → ℤ, x = ∑ i, (c i : 𝓞 (Ffix p (K := K) H)) * etaO p ζ hζ g H i := by
    intro x
    refine ⟨fun i => B.repr x i, ?_⟩
    conv_lhs => rw [← B.sum_repr x]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hB i, zsmul_eq_mul]
  obtain ⟨hmax, hequiv⟩ := prime_above_p p (fun i : Fin N => etaO p ζ hζ g H i) ((Nat.card H : ℕ) : ℤ)
    hspan (primeIdeal p ζ hζ g H N) rfl hne
  refine ⟨hmax, hequiv, fun Q hQ hpQ => ?_⟩
  have hPmax : P.IsMaximal :=
    hPprime.isMaximal (by rw [hPdef]; exact fun h => hprime.ne_zero (Ideal.span_singleton_eq_bot.1 h))
  have hinj : Function.Injective (incl p (K := K) H) := by
    intro x y hxy
    apply RingOfIntegers.ext
    have := congrArg (fun z : 𝓞 K => (z : K)) hxy
    exact (algebraMap (Ffix p (K := K) H) K).injective this
  obtain ⟨Q', -, hQ'prime, hQ'under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 K) Q (⊥ : Ideal (𝓞 K)) (by
      intro x hx
      have hx0 : incl p (K := K) H x = 0 := hx
      have : x = 0 := hinj (by rw [hx0, map_zero])
      rw [this]; exact Q.zero_mem)
  have hQ'eq : Q'.comap (incl p (K := K) H) = Q := hQ'under
  have hpQ' : (p : 𝓞 K) ∈ Q' := by
    rw [← hQ'eq, Ideal.mem_comap, map_natCast] at hpQ
    exact hpQ
  have hass := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime (K := K) p hζ
  have hmem : (hζ.toInteger - 1) ^ (p - 1) ∈ Q' := Ideal.mem_of_dvd _ hass.symm.dvd hpQ'
  have hz : hζ.toInteger - 1 ∈ Q' := hQ'prime.mem_of_pow_mem _ hmem
  have hPQ' : P ≤ Q' := by
    rw [hPdef, Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]; exact hz
  have hPeq : P = Q' := hPmax.eq_of_le hQ'prime.ne_top hPQ'
  have h𝔭I : primeIdeal p ζ hζ g H N = I := hmax.eq_of_le hItop hle
  rw [h𝔭I, hIdef, hPeq, hQ'eq]

end U12L16
