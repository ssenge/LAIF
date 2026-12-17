import Mathlib
import CycD
import U12XT15_Field
/-! # Lemma 16(c): the prime of `O_{F_H}` above `p`

With the periods a `Z`-basis of `O_F`, the ideal `𝔭 = p O_F + Σ_i (η_i - f) O_F` is maximal and
`O_F / 𝔭 ≅ F_p`. Properness of `𝔭` comes from the prime element `ζ - 1` of `Z[ζ]`. -/
open CycD NumberField Module IntermediateField

namespace U12XT15

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K]
  [FiniteDimensional ℚ K]

open Classical in
/-- The ideal `𝔭 = p O_F + Σ_i (η_i - f) O_F` of `O_{F_H}`. -/
noncomputable def primeAbove (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) :
    Ideal (𝓞 (FF p (K := K) H)) :=
  Ideal.span (insert (p : 𝓞 (FF p (K := K) H))
    (Set.range fun i : Fin N => bper p (K := K) g H N i - ((Nat.card H : ℕ) : 𝓞 (FF p (K := K) H))))

open Classical in
lemma primeAbove_ne_top (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) :
    primeAbove p (K := K) g H N ≠ ⊤ := by
  have hζ := zt_prim p (K := K)
  let ζ' : 𝓞 K := hζ.toInteger
  let I : Ideal (𝓞 K) := Ideal.span {ζ' - 1}
  have hI : I ≠ ⊤ := by
    intro h
    exact (hζ.zeta_sub_one_prime').not_isUnit (Ideal.span_singleton_eq_top.1 h)
  let φ : 𝓞 (FF p (K := K) H) →+* 𝓞 K :=
    RingOfIntegers.mapRingHom (algebraMap (FF p (K := K) H) K)
  have hle : primeAbove p (K := K) g H N ≤ I.comap φ := by
    unfold primeAbove
    rw [Ideal.span_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · simp only [SetLike.mem_coe, Ideal.mem_comap, map_natCast]
      exact Ideal.mem_span_singleton.2 hζ.toInteger_sub_one_dvd_prime'
    · simp only [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_natCast]
      have key : φ (bper p (K := K) g H N i) - ((Nat.card H : ℕ) : 𝓞 K)
          = ∑ h : H, (ζ' ^ ((((g ^ (i : ℕ) * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p)).val) - 1) := by
        have h1 : φ (bper p (K := K) g H N i)
            = ∑ h : H, ζ' ^ ((((g ^ (i : ℕ) * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p)).val) := by
          apply Subtype.ext
          change ((RingOfIntegers.mapRingHom (algebraMap (FF p (K := K) H) K)
            (bper p (K := K) g H N i) : 𝓞 K) : K) = _
          rw [RingOfIntegers.mapRingHom_apply]
          simp [bper, etaO, eta, eZ, ζ', zt]
          refine Eq.trans ?_ (map_sum (algebraMap (𝓞 K) K) _ _).symm
          exact Finset.sum_congr rfl (fun h _ => rfl)
        rw [h1, Finset.sum_sub_distrib]
        simp [Nat.card_eq_fintype_card]
      rw [key]
      refine Ideal.sum_mem _ (fun h _ => ?_)
      rw [Ideal.mem_span_singleton]
      simpa using sub_one_dvd_pow_sub_one ζ' ((((g ^ (i : ℕ) * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p)).val)
  intro htop
  rw [htop] at hle
  have : (1 : 𝓞 K) ∈ I := by
    have := hle (Submodule.mem_top (R := 𝓞 (FF p (K := K) H)) (x := 1))
    simpa using this
  exact hI ((Ideal.eq_top_iff_one _).2 this)

open Classical in
/-- **Lemma 16(c).** If the periods are a `Z`-basis of `O_{F_H}` (Lemma 16(a)), then `𝔭` is a maximal ideal
with `O_{F_H}/𝔭 ≅ F_p`, the ring map being `η_i ↦ f mod p`. -/
theorem prime_above_p_FF (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ)
    (hspan : Submodule.span ℤ (Set.range (bper p (K := K) g H N)) = ⊤) :
    (primeAbove p (K := K) g H N).IsMaximal ∧
      Nonempty ((𝓞 (FF p (K := K) H) ⧸ primeAbove p (K := K) g H N) ≃+* ZMod p) := by
  refine CycD.prime_above_p p (bper p (K := K) g H N) (Nat.card H : ℤ) (fun x => ?_)
    (primeAbove p (K := K) g H N) (by unfold primeAbove; simp) (primeAbove_ne_top p g H N)
  have hx : x ∈ Submodule.span ℤ (Set.range (bper p (K := K) g H N)) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  exact ⟨c, by rw [← hc]; simp [zsmul_eq_mul]⟩

end U12XT15
