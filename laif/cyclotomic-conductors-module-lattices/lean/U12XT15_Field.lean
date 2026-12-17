import Mathlib
import CycD
import U12XT15_ZBasis
/-! # The subfield of `Q(ζ_p)` fixed by a subgroup, and its periods

For `K = Q(ζ_p)` and a subgroup `H` of `(Z/pZ)^*` the field `F_H` is the fixed field of the image of `H` in the
Galois group. The Gaussian periods `η_i = Σ_{h ∈ H} ζ^{g^i h}` lie in `F_H`, `[F_H : Q] = [(Z/pZ)^* : H]`, and
`Tr_{K/Q} x = |H| Tr_{F_H/Q} x` for `x ∈ F_H`. -/
open CycD Matrix NumberField Module IntermediateField

namespace U12XT15

section
variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K] [FiniteDimensional ℚ K]

/-- The fixed primitive `p`-th root of unity of `K`. -/
noncomputable def zt : K := IsCyclotomicExtension.zeta p ℚ K

lemma zt_prim : IsPrimitiveRoot (zt p : K) p := IsCyclotomicExtension.zeta_spec p ℚ K

lemma irr_cyc : Irreducible (Polynomial.cyclotomic p ℚ) := Polynomial.cyclotomic.irreducible_rat hp.out.pos

/-- The automorphism of `K` sending `ζ` to `ζ^u`. -/
noncomputable def galOf : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K) :=
  ((IsCyclotomicExtension.autEquivPow K (irr_cyc p)).symm : (ZMod p)ˣ ≃* (K ≃ₐ[ℚ] K)).toMonoidHom

lemma galOf_inj : Function.Injective (galOf p : (ZMod p)ˣ →* (K ≃ₐ[ℚ] K)) :=
  (IsCyclotomicExtension.autEquivPow K (irr_cyc p)).symm.injective

lemma galOf_zt (u : (ZMod p)ˣ) : galOf p u (zt p : K) = (zt p : K) ^ (u : ZMod p).val :=
  IsCyclotomicExtension.autEquivPow_symm_apply_zeta K (irr_cyc p) u

lemma pow_val_mul (a b : ZMod p) : (zt p : K) ^ (a * b).val = (zt p : K) ^ (a.val * b.val) := by
  rw [ZMod.val_mul]
  conv_rhs => rw [← Nat.mod_add_div (a.val * b.val) p, pow_add, pow_mul, (zt_prim p (K := K)).pow_eq_one,
    one_pow, mul_one]

lemma galOf_eZ (u : (ZMod p)ˣ) (a : ZMod p) :
    galOf p u (eZ p (zt p : K) a) = eZ p (zt p : K) ((u : ZMod p) * a) := by
  unfold eZ
  rw [map_pow, galOf_zt, ← pow_mul, pow_val_mul, mul_comm]

/-- The subgroup of the Galois group that is the image of `H`. -/
noncomputable def galSub (H : Subgroup (ZMod p)ˣ) : Subgroup (K ≃ₐ[ℚ] K) := H.map (galOf p)

/-- The subfield of `K = Q(ζ_p)` fixed by (the image of) `H`. -/
noncomputable def FF (H : Subgroup (ZMod p)ˣ) : IntermediateField ℚ K :=
  IntermediateField.fixedField (galSub p (K := K) H)

open Classical in
lemma eta_mem (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) :
    eta p (zt p : K) g H i ∈ FF p (K := K) H := by
  rw [FF, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  obtain ⟨h0, hh0, rfl⟩ := Subgroup.mem_map.1 hσ
  unfold eta
  rw [map_sum]
  simp_rw [galOf_eZ]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨h0, hh0⟩ : H)) _ _ (fun h => ?_)
  congr 1
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, Units.val_mul]
  ring


lemma finrank_K_FF (H : Subgroup (ZMod p)ˣ) :
    finrank (FF p (K := K) H) K = Nat.card H := by
  have := IntermediateField.finrank_fixedField_eq_card (F := ℚ) (E := K) (galSub p (K := K) H)
  rw [FF, this, galSub, Subgroup.card_map_of_injective (galOf_inj p)]

lemma finrank_FF (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hd : PeriodData p g H N) :
    finrank ℚ (FF p (K := K) H) = N := by
  have h1 := finrank_K_FF p (K := K) H
  have h2 := Module.finrank_mul_finrank ℚ (FF p (K := K) H) K
  have h3 : finrank ℚ K = p - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp.out]
  rw [h1, h3] at h2
  have h4 := card_mul_N p g H N hd
  have hpos : 0 < Nat.card H := Nat.card_pos
  have : Nat.card H * finrank ℚ (FF p (K := K) H) = Nat.card H * N := by
    rw [h4, ← h2, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left hpos this

lemma trace_FF (H : Subgroup (ZMod p)ˣ) (x : FF p (K := K) H) :
    Algebra.trace ℚ K (x : K) = (Nat.card H : ℚ) * Algebra.trace ℚ (FF p (K := K) H) x := by
  rw [← Algebra.trace_trace (R := ℚ) (S := FF p (K := K) H) (T := K)]
  have : Algebra.trace (FF p (K := K) H) K (x : K) = (Nat.card H : FF p (K := K) H) * x := by
    have h := Algebra.trace_algebraMap (R := FF p (K := K) H) (S := K) x
    rw [finrank_K_FF] at h
    simpa [nsmul_eq_mul] using h
  rw [this, show ((Nat.card H : FF p (K := K) H) * x) = (Nat.card H : ℚ) • x by
    rw [Rat.smul_def]; simp]
  rw [map_smul]; simp

open Classical in
lemma eta_isIntegral (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) :
    IsIntegral ℤ (eta p (zt p : K) g H i) := by
  unfold eta
  refine IsIntegral.sum _ (fun h _ => ?_)
  exact ((zt_prim p (K := K)).isIntegral hp.out.pos).pow _


instance nfK : NumberField K := ⟨⟩

open Classical in
/-- The period `η_i` as an element of the ring of integers of `F_H`. -/
noncomputable def etaO (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (i : ℕ) : 𝓞 (FF p (K := K) H) :=
  ⟨⟨eta p (zt p : K) g H i, eta_mem p g H i⟩, by
    exact (isIntegral_algebraMap_iff (A := ↥(FF p (K := K) H)) (B := K)).1 (eta_isIntegral p g H i)⟩

open Classical in
lemma trace_etaO_mul (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hd : PeriodData p g H N)
    (i j : Fin N) :
    ((Algebra.trace ℤ (𝓞 (FF p (K := K) H)) (etaO p g H i * etaO p g H j) : ℤ) : ℚ) =
      (p : ℚ) * (if i = j then 1 else 0) - (Nat.card H : ℚ) := by
  have hf : (0 : ℚ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have h1 : ((Algebra.trace ℤ (𝓞 (FF p (K := K) H)) (etaO p g H i * etaO p g H j) : ℤ) : ℚ) =
      Algebra.trace ℚ (FF p (K := K) H) (((etaO p g H i * etaO p g H j : 𝓞 (FF p (K := K) H))) :
        FF p (K := K) H) := by
    have e1 := Algebra.algebraMap_intTrace (A := ℤ) (K := ℚ) (L := FF p (K := K) H)
      (B := 𝓞 (FF p (K := K) H)) (etaO p g H i * etaO p g H j)
    have e2 : Algebra.intTrace ℤ (𝓞 (FF p (K := K) H)) = Algebra.trace ℤ (𝓞 (FF p (K := K) H)) :=
      Algebra.intTrace_eq_trace ℤ (𝓞 (FF p (K := K) H))
    rw [e2] at e1
    exact e1
  rw [h1]
  have h2 := trace_FF p (K := K) H (((etaO p g H i * etaO p g H j : 𝓞 (FF p (K := K) H))) :
        FF p (K := K) H)
  have h3 : ((((etaO p g H i * etaO p g H j : 𝓞 (FF p (K := K) H))) : FF p (K := K) H) : K) =
      eta p (zt p : K) g H i * eta p (zt p : K) g H j := rfl
  rw [h3, trace_eta_mul p (zt p) (zt_prim p) g H N hd i j i.2 j.2] at h2
  have : Algebra.trace ℚ (FF p (K := K) H) (((etaO p g H i * etaO p g H j : 𝓞 (FF p (K := K) H))) :
        FF p (K := K) H) = ((p : ℚ) * (Nat.card H) * (if (i : ℕ) = j then 1 else 0) - (Nat.card H : ℚ) ^ 2)
          / Nat.card H := by
    rw [h2]; field_simp
  rw [this]
  have hij : ((i : ℕ) = j) ↔ i = j := Fin.val_inj
  by_cases h : i = j
  · simp [h]; field_simp
  · have h' : ¬ ((i : ℕ) = j) := fun e => h (Fin.ext e)
    simp [h, h']; field_simp


open Classical in
/-- The periods `η_0, ..., η_{N-1}` as a family in `O_{F_H}`. -/
noncomputable def bper (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) : Fin N → 𝓞 (FF p (K := K) H) :=
  fun i => etaO p g H i

open Classical in
lemma discr_periods (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hd : PeriodData p g H N)
    (hN : 1 ≤ N) : Algebra.discr ℤ (bper p (K := K) g H N) = (p : ℤ) ^ (N - 1) := by
  have hpe : p = Nat.card H * N + 1 := by
    have := card_mul_N p g H N hd; have := hp.out.two_le; omega
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.discr_def, Int.cast_pow, Int.cast_natCast]
  have hm : (Algebra.traceMatrix ℤ (bper p (K := K) g H N)).map (Int.cast : ℤ → ℚ) = gramP p (Nat.card H) N := by
    ext i j
    simp only [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply, bper]
    rw [trace_etaO_mul p g H N hd i j]
    simp only [gramP, CycD.J, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
    by_cases h : i = j <;> simp [h]
  have := (Int.castRingHom ℚ).map_det (Algebra.traceMatrix ℤ (bper p (K := K) g H N))
  rw [show (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ (bper p (K := K) g H N)).det
      = ((Algebra.traceMatrix ℤ (bper p (K := K) g H N)).det : ℚ) from rfl] at this
  rw [this]
  have hm' : (Int.castRingHom ℚ).mapMatrix (Algebra.traceMatrix ℤ (bper p (K := K) g H N)) = gramP p (Nat.card H) N := hm
  rw [hm']
  exact det_gramP p (Nat.card H) N hN hpe

/-- **Lemma 16(a).** If `|Δ_{F_H}| = p^(N-1)` (conductor-discriminant formula for `F_H`), then the periods
`η_0, ..., η_{N-1}` are a `Z`-basis of the ring of integers `O_{F_H}`. -/
theorem periods_zbasis (g : (ZMod p)ˣ) (H : Subgroup (ZMod p)ˣ) (N : ℕ) (hd : PeriodData p g H N)
    (hN : 1 ≤ N) (hdisc : |NumberField.discr (FF p (K := K) H)| = (p : ℤ) ^ (N - 1)) :
    LinearIndependent ℤ (bper p (K := K) g H N) ∧
      Submodule.span ℤ (Set.range (bper p (K := K) g H N)) = ⊤ := by
  refine zbasis_of_discr (F := FF p (K := K) H) (by rw [Fintype.card_fin, finrank_FF p g H N hd]) _ ?_
  rw [discr_periods p g H N hd hN, hdisc]
  exact (abs_of_nonneg (by positivity : (0:ℤ) ≤ (p:ℤ) ^ (N - 1)))

end
end U12XT15
