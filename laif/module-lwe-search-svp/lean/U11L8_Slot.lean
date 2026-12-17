import Mathlib
import MlweI
import U11L8_Crt
import U11L8_Alg

/-!
# Lemma 8 on the concrete slots, and a concrete instance of its hypotheses

`lemma8_concrete` is Lemma 8 for the algebra of `U11L8_Alg` (residue field `ZMod q`, slot group
`(ZMod c)ˣ`) and any torus with a positive invariant noise law, from the single-sample smoothing
estimate `Smooth8`.  The slot torus `slotTN` of precision `p` (a product of cyclic groups of order
`q 2^p`) with uniform noise is an instance in which all hypotheses of `theorem7_concrete` hold
together.
-/

open MlweH MlweI Real MlweC MlweE MlweD

namespace U11L8

/-- **Lemma 8 (search from decision)** on the concrete slots: for a prime `q ≡ 1 (mod c)` and
`α² q² ≥ (2/π)(N ln 5 + ln(20m/δ) + 1)`, a `δ`-distinguisher gives a `3/4`-solver for
`MLWE^c_{k,M,q,α}` with `M = m N k q T`, given the smoothing estimate for the noise law. -/
theorem lemma8_concrete (X : ∀ c q, TorusNoise c q) (OutW : ℕ → ℕ → ℝ → ℝ → Prop)
    (hS : Smooth8 (mkData X (fun _ => 1) OutW)) :
    MlweD.Lemma8Stmt (mkData X (fun _ => 1) OutW).toW.iface :=
  lemma8Stmt_world _ hS

/-- The modulus of the slot torus of precision `p`. -/
abbrev Qm (q p : ℕ) := pr q * 2 ^ p

instance (q p : ℕ) : NeZero (Qm q p) := ⟨by
  have := (pr_fact q).out.pos; positivity⟩

/-- Multiplication by `2^p` as a map `ZMod (pr q) →+ ZMod (pr q * 2^p)` (the map `x ↦ x/q` in
units of `1/(q 2^p)`). -/
def scale (q p : ℕ) : ZMod (pr q) →+ ZMod (Qm q p) :=
  ZMod.lift (pr q) ⟨(AddMonoidHom.mulLeft ((2 : ZMod (Qm q p)) ^ p)).comp (Int.castAddHom _), by
    simp only [AddMonoidHom.comp_apply, Int.coe_castAddHom, AddMonoidHom.coe_mulLeft]
    have : ((pr q : ℤ) : ZMod (Qm q p)) * 2 ^ p = 0 := by
      have h : (((pr q * 2 ^ p : ℕ)) : ZMod (Qm q p)) = 0 := ZMod.natCast_self _
      push_cast at h
      simpa using h
    rw [mul_comm]; exact this⟩

/-- The slot torus of precision `p` with uniform noise: `T = (ZMod c)ˣ → ZMod (q 2^p)`, `ι` is
`scale` in each slot, `σ` the shift of the slots. -/
noncomputable def slotTN (p c q : ℕ) : TorusNoise c q where
  T := Uc c → ZMod (Qm q p)
  σ := fun t => σEquiv t
  ι := AddMonoidHom.compLeft (scale q p) (Uc c)
  hσ := fun t x => rfl
  ν := fun _ _ => (Fintype.card (Uc c → ZMod (Qm q p)) : ℝ)⁻¹
  hνpos := fun _ _ => by
    have : (0 : ℝ) < Fintype.card (Uc c → ZMod (Qm q p)) := Nat.cast_pos.2 Fintype.card_pos
    positivity
  hν1 := fun _ => by
    have : (0 : ℝ) < Fintype.card (Uc c → ZMod (Qm q p)) := Nat.cast_pos.2 Fintype.card_pos
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  hνσ := fun _ _ _ => rfl

/-- The data of the slot instance. -/
noncomputable def slotData (p : ℕ) : Data8 := mkData (slotTN p) (fun _ => 1) (fun _ _ _ f => 0 ≤ f)

lemma slot_Pnu (p c q : ℕ) (α : ℝ) :
    Pnu ((slotTN p c q).toAlg).ι (((slotTN p c q).toAlg).ν α) =
      fun _ => (Fintype.card (slotTN p c q).T : ℝ)⁻¹ := by
  funext b
  have a3 : (0 : ℝ) < Fintype.card (Uc c → ZMod (Qm q p)) := Nat.cast_pos.2 Fintype.card_pos
  show ∑ y : Uc c → Fq q, (Fintype.card (Uc c → Fq q) : ℝ)⁻¹ *
    (Fintype.card (Uc c → ZMod (Qm q p)) : ℝ)⁻¹ = (Fintype.card (Uc c → ZMod (Qm q p)) : ℝ)⁻¹
  have a4 : (0 : ℝ) < Fintype.card (Uc c → Fq q) := Nat.cast_pos.2 Fintype.card_pos
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **Non-vacuity**: for the slot torus with uniform noise, all hypotheses of the assembly hold
together (given Pinsker's inequality on finite spaces). -/
theorem exists_world_slot (p : ℕ) (hPins : ∀ (Ω : Type) [Fintype Ω], Pinsker Ω) :
    ∃ Ce : ℝ, 0 < Ce ∧ (slotData p).toW.WorldOK ∧ (slotData p).toW.PinskerAll ∧
      (slotData p).toW.GaussKL ∧ (slotData p).toW.OutMonoW ∧ (slotData p).toW.InitOut ∧
      (slotData p).toW.Prop22 Ce ∧ Smooth8 (slotData p) := by
  refine ⟨1, one_pos, ?_, fun c k q m => hPins _, ?_, ?_, ?_, ?_, ?_⟩
  · intro c P _
    exact ⟨toW_DS_isLaw (slotData p) c P.k P.q P.m P.α, toW_DS_isLaw (slotData p) c P.k P.q P.m (sphPar P).α,
      toW_DS_pos (slotData p) c P.k P.q P.m P.α, one_pos⟩
  · intro c P _
    have hDG : (slotData p).toW.DG c P.k P.q P.m (sphPar P).α =
        (slotData p).toW.DS c P.k P.q P.m P.α := rfl
    rw [hDG]
    refine le_trans (le_of_eq (kl_self _ (toW_DS_pos (slotData p) c P.k P.q P.m P.α))) ?_
    show (0 : ℝ) ≤ 1 * (1 - 1 / (1 + P.δ / (50 * sqrt 1))) ^ 2 / 2
    positivity
  · intro c d ε₁ ε₂ f₁ f₂ _ hf h
    exact le_trans h hf
  · intro c d ε
    exact ⟨1, one_pos, zero_le_one⟩
  · intro c P _ s _ _ _ r sw _ hsw _ _
    exact (one_div_pos.2 hsw).le
  · intro c N k m q α δ _ _ _ _ _ hm _ _ hδ0 _ _
    show tv (Pnu ((slotTN p c q).toAlg).ι (((slotTN p c q).toAlg).ν α))
      (fun _ => (Fintype.card (slotTN p c q).T : ℝ)⁻¹) ≤ _
    rw [slot_Pnu]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [tv, sub_self, abs_zero, Finset.sum_const_zero, zero_div]
    positivity

open Polynomial in
/-- **Chinese remainder isomorphism on the slots of `Alg8`**: for a prime `q ≡ 1 (mod c)`, the
ring `(ZMod q)[X]/(Φ_c)` is isomorphic to the slot ring `Uc c → Fq q`, and the substitution
`X ↦ X^t` is the shift of the slot index by `t`. -/
theorem slots_crt (c q : ℕ) (hc : 3 ≤ c) (hq : q.Prime) (hqc : q ≡ 1 [MOD c]) :
    ∃ e : AdjoinRoot (cyclotomic (max c 1) (ZMod (pr q))) ≃+* (Uc c → Fq q),
      ∀ (f : (ZMod (pr q))[X]) (t u : Uc c),
        e (AdjoinRoot.mk _ (f.comp (Polynomial.X ^ (t : ZMod (max c 1)).val))) u =
          e (AdjoinRoot.mk _ f) (u * t) := by
  have hpr : pr q = q := by unfold pr; simp [hq]
  have hmax : max c 1 = c := by omega
  have hdvd : max c 1 ∣ pr q - 1 := by
    rw [hpr, hmax]
    exact (Nat.modEq_iff_dvd' hq.one_le).1 hqc.symm
  have hc0 : NeZero (max c 1) := ⟨by omega⟩
  obtain ⟨ω, hω⟩ := exists_prim (pr q) (max c 1) hdvd
  have hne : NeZero ((max c 1 : ℕ) : ZMod (pr q)) := cast_ne_zero hdvd (by omega)
  exact ⟨crt hω, fun f t u => crtHom_galois hω f t u⟩

/-- **Theorem 7 with concrete slots**: the assembly of Corollary 6, Lemma 8 and the numerical
conditions, for the algebra of `U11L8_Alg`, from the cited hypotheses. -/
theorem theorem7_concrete (TN : ∀ c q, TorusNoise c q) (OutW : ℕ → ℕ → ℝ → ℝ → Prop) {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (hW : (mkData TN (fun _ => 1) OutW).toW.WorldOK)
    (hP : (mkData TN (fun _ => 1) OutW).toW.PinskerAll) (hK : (mkData TN (fun _ => 1) OutW).toW.GaussKL) (hm : (mkData TN (fun _ => 1) OutW).toW.OutMonoW) (hI : (mkData TN (fun _ => 1) OutW).toW.InitOut)
    (h22 : (mkData TN (fun _ => 1) OutW).toW.Prop22 Ce) (hS : Smooth8 (mkData TN (fun _ => 1) OutW)) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ ∀ C : ℝ, 2 * C₆ ≤ C →
      ∀ (c N d k m q : ℕ), 3 ≤ c → N = Nat.totient c → 1 ≤ d → d ≤ k → 1 ≤ m → q.Prime →
        Nat.ModEq c q 1 → ∀ (α δ ε κ ℓ : ℝ), 0 < α → α < 1 → 0 < δ → δ ≤ 1 → 1 ≤ ℓ →
        ε = ((N * d : ℕ) * (M8 m N k q δ : ℕ) * log (2 / α)) ^ (-C) →
        κ = sqrt (log (1 / ε) + log ℓ) →
        C * sqrt (N * d : ℕ) * κ * (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤ α * q →
        (mkData TN (fun _ => 1) OutW).toW.Dist c k q α m δ →
        (mkData TN (fun _ => 1) OutW).toW.OutW c d ε (C * (N * d : ℕ) * κ / α * (((M8 m N k q δ : ℕ) + 1) * N) ^
          ((1 : ℝ) / 4)) ∧
        (((M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤
          4 * N * (m * k * q * log (16 * N * k * q)) ^ ((1 : ℝ) / 4) / sqrt δ := by
  obtain ⟨C₆, hC6, hCor⟩ := SWorld.cor6Spec_world hC1 hCe hW hP hK hm hI h22
  have hL8 := lemma8Stmt_world _ hS
  have hmono : OutMono (mkData TN (fun _ => 1) OutW).toW.iface := fun c d ε₁ ε₂ f₁ f₂ h1 h2 h3 => hm c d ε₁ ε₂ f₁ f₂ h1 h2 h3
  refine ⟨C₆, hC6, fun C hC c N d k m q hc hN hd hdk hm1 hq hqc α δ ε κ ℓ hα0 hα1 hδ0 hδ1 hℓ hε hκ
    hcond hD => ?_⟩
  exact theorem7 (mkData TN (fun _ => 1) OutW).toW.iface hC6 hC hCor hL8 hmono c N d k m q hc hN hd hdk hm1 hq hqc α δ ε κ ℓ
    hα0 hα1 hδ0 hδ1 hℓ hε hκ hcond hD

end U11L8
