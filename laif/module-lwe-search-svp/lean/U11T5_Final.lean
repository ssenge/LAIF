import Mathlib
import MlweI
import MlweJ
import MlweK
import U11T5_CRT
import U11T5_Torus
/-! Theorem 5 (Corollary 6) and Theorem 7 over the cyclotomic ring modulo `q`.

The solver world is built from the algebra `algNF` (torus `(ZMod q)[X]/(Φ_c)`, slot embedding the
inverse Chinese remainder isomorphism, Galois action, invariant noise).  The output predicate is
the concrete lattice predicate of `MlweJ`.  The cited hypotheses that remain are Pinsker's
inequality and the one-round step `Prop22`; the smoothing estimate `Smooth8`, the world laws, the
divergence bound, monotonicity and the initial output are proved. -/
open Real MlweC MlweE MlweH MlweI

namespace U11T5

/-- The data of the world: the cyclotomic algebra and the output predicate `O`. -/
noncomputable def dataNF (O : ℕ → ℕ → ℝ → ℝ → Prop) : Data8 where
  A := algNF
  DG := fun c k q m α x => (Fintype.card (Fin k → (algNF c q).U → (algNF c q).F) : ℝ)⁻¹ *
    wSmp ((algNF c q).ν α) x.2
  Y := fun _ _ => 1
  OutW := O

lemma dataNF_DG (O) (c k q m : ℕ) (α' α : ℝ) :
    (dataNF O).toW.DG c k q m α' = (dataNF O).toW.DS c k q m α := rfl

/-- The slot embedding is bijective when the cyclotomic polynomial splits. -/
lemma split_of {c q : ℕ} (hc : 3 ≤ c) (hq : q.Prime) (hqc : Nat.ModEq c q 1) :
    ∃ ζ : Fq q, IsPrimitiveRoot ζ (max c 1) := by
  have hpr : pr q = q := by unfold pr; simp [hq]
  have hdvd : c ∣ pr q - 1 := by
    rw [hpr]; exact (Nat.modEq_iff_dvd' hq.one_le).1 hqc.symm
  have hmax : max c 1 = c := max_eq_left (by omega)
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot (pr q) c (by omega) hdvd
  exact ⟨ζ, by rw [hmax]; exact hζ⟩

/-- For a uniform secret, the law of `ι y + e` is uniform on the torus when `ι` is bijective. -/
lemma pnu_uniform {c q : ℕ} (ν : Tq c q → ℝ) (hν : ∑ x, ν x = 1)
    (hb : Function.Bijective (iotaNF c q)) (α : ℝ) :
    Pnu (iotaNF c q) ν = fun _ => (Fintype.card (Tq c q) : ℝ)⁻¹ := by
  funext b
  unfold Pnu
  rw [← Finset.mul_sum]
  have hcard : Fintype.card (Uc c → Fq q) = Fintype.card (Tq c q) :=
    Fintype.card_congr (Equiv.ofBijective _ hb)
  rw [hcard]
  have : ∑ y : Uc c → Fq q, ν (b - iotaNF c q y) = 1 := by
    rw [← hν]
    exact Fintype.sum_equiv ((Equiv.ofBijective _ hb).trans (Equiv.subLeft b)) _ _ (fun y => rfl)
  rw [this, mul_one]

/-- The smoothing estimate `Smooth8` holds in the cyclotomic world: the slot embedding is a
bijection, so the law of `ι y + e` is exactly uniform. -/
theorem smooth8_NF (O) : Smooth8 (dataNF O) := by
  intro c N k m q α δ hc _ hq hqc _ hm _ _ hδ0 _ _
  have hb := iota_bij c q (split_of hc hq hqc)
  show tv (Pnu (iotaNF c q) (nuNF c q α)) (fun _ => (Fintype.card (Tq c q) : ℝ)⁻¹) ≤ _
  rw [pnu_uniform (nuNF c q α) (nuNF_sum c q α) hb α]
  have : tv (fun _ : Tq c q => (Fintype.card (Tq c q) : ℝ)⁻¹)
      (fun _ : Tq c q => (Fintype.card (Tq c q) : ℝ)⁻¹) = 0 := by simp [tv]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [this]
  positivity


lemma dataNF_worldOK (O) : (dataNF O).toW.WorldOK := by
  intro c P _
  exact ⟨toW_DS_isLaw (dataNF O) c P.k P.q P.m _, toW_DS_isLaw (dataNF O) c P.k P.q P.m _,
    toW_DS_pos (dataNF O) c P.k P.q P.m _, one_pos⟩

lemma dataNF_gaussKL (O) : (dataNF O).toW.GaussKL := by
  intro c P _
  rw [dataNF_DG O c P.k P.q P.m (sphPar P).α P.α]
  refine le_trans (le_of_eq (kl_self _ (toW_DS_pos (dataNF O) c P.k P.q P.m P.α))) ?_
  show (0 : ℝ) ≤ 1 * (1 - 1 / (1 + P.δ / (50 * sqrt 1))) ^ 2 / 2
  positivity

/-- **Corollary 6 (Theorem 5 with spherical noise) over `Z[ζ_c]/q`**, with the concrete lattice
output predicate: only Pinsker's inequality and the one-round step `Prop22` are cited. -/
theorem theorem5_cyclotomic (D : MlweJ.LatData) (hPins : ∀ (Ω : Type) [Fintype Ω], Pinsker Ω)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce)
    (h22 : (dataNF D.OutW).toW.Prop22 Ce) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ MlweD.Cor6Spec (dataNF D.OutW).toW.iface C₆ :=
  SWorld.cor6Spec_world hC1 hCe (dataNF_worldOK D.OutW) (fun c k q m => hPins _)
    (dataNF_gaussKL D.OutW) (MlweJ.outMono D (dataNF D.OutW).toW)
    (MlweJ.initOut' D (dataNF D.OutW).toW) h22

/-- **Theorem 7 over `Z[ζ_c]/q`** (decision Module-LWE), with the concrete lattice output
predicate: only Pinsker's inequality and the one-round step `Prop22` are cited. -/
theorem theorem7_cyclotomic (D : MlweJ.LatData) (hPins : ∀ (Ω : Type) [Fintype Ω], Pinsker Ω)
    {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce)
    (h22 : (dataNF D.OutW).toW.Prop22 Ce) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ ∀ C : ℝ, 2 * C₆ ≤ C →
      ∀ (c N d k m q : ℕ), 3 ≤ c → N = Nat.totient c → 1 ≤ d → d ≤ k → 1 ≤ m → q.Prime →
        Nat.ModEq c q 1 → ∀ (α δ ε κ ℓ : ℝ), 0 < α → α < 1 → 0 < δ → δ ≤ 1 → 1 ≤ ℓ →
        ε = ((N * d : ℕ) * (MlweD.M8 m N k q δ : ℕ) * log (2 / α)) ^ (-C) →
        κ = sqrt (log (1 / ε) + log ℓ) →
        C * sqrt (N * d : ℕ) * κ * (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤ α * q →
        (dataNF D.OutW).toW.Dist c k q α m δ →
        (dataNF D.OutW).toW.OutW c d ε (C * (N * d : ℕ) * κ / α *
          (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4)) ∧
        (((MlweD.M8 m N k q δ : ℕ) + 1) * N) ^ ((1 : ℝ) / 4) ≤
          4 * N * (m * k * q * log (16 * N * k * q)) ^ ((1 : ℝ) / 4) / sqrt δ :=
  theorem7_model (dataNF D.OutW) hC1 hCe (dataNF_worldOK D.OutW) (fun c k q m => hPins _) (dataNF_gaussKL D.OutW)
    (MlweJ.outMono D (dataNF D.OutW).toW) (MlweJ.initOut' D (dataNF D.OutW).toW) h22
    (smooth8_NF D.OutW)

/-! ## Non-vacuity -/

lemma dataNF_test_gap (O) (c k q n : ℕ) (α : ℝ) :
    mean ((dataNF O).toW.Dreal c k q (n + 1) α) test0 -
      mean ((dataNF O).toW.Dunif c k q (n + 1)) test0 =
      (Fintype.card (Fin k → Uc c → Fq q) : ℝ)⁻¹ *
        (nuNF c q α 0 - (Fintype.card (Tq c q) : ℝ)⁻¹) := by
  have h1 := real_test (F := (algNF c q).F) (U := (algNF c q).U) (T := (algNF c q).T) (k := k)
    (algNF c q).ι ((algNF c q).ν α) ((algNF c q).hν1 α) n
  have h2 := unif_test (F := (algNF c q).F) (U := (algNF c q).U) (T := (algNF c q).T) (k := k) n
  have e1 : mean ((dataNF O).toW.Dreal c k q (n + 1) α) test0 = _ := h1
  have e2 : mean ((dataNF O).toW.Dunif c k q (n + 1)) test0 = _ := h2
  rw [e1, e2]
  show (Fintype.card (Fin k → Uc c → Fq q) : ℝ)⁻¹ * nuNF c q α 0 -
    (Fintype.card (Fin k → Uc c → Fq q) : ℝ)⁻¹ * (Fintype.card (Tq c q) : ℝ)⁻¹ = _
  ring


/-- **The premise `Dist` holds** in the cyclotomic world: for all parameters with `m ≥ 1` there is
`δ` with `0 < δ ≤ 1` and a `δ`-distinguisher. -/
theorem dataNF_dist (O) (c k q m : ℕ) (α : ℝ) (hm : 1 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (dataNF O).toW.Dist c k q α m δ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set g := (Fintype.card (Fin k → Uc c → Fq q) : ℝ)⁻¹ *
    (nuNF c q α 0 - (Fintype.card (Tq c q) : ℝ)⁻¹) with hg
  have hT : (1 : ℝ) < Fintype.card (Tq c q) := by
    have : 1 < Fintype.card (Tq c q) := by
      rw [Fintype.one_lt_card_iff_nontrivial]
      haveI : Nontrivial (Tq c q) := AdjoinRoot.nontrivial _ (by
        have := Polynomial.degree_cyclotomic_pos (max c 1) (Fq q) (by omega)
        exact ne_of_gt this)
      infer_instance
    exact_mod_cast this
  have hgpos : 0 < g := by
    have a1 : (0 : ℝ) < Fintype.card (Fin k → Uc c → Fq q) := Nat.cast_pos.2 Fintype.card_pos
    refine mul_pos (inv_pos.2 a1) ?_
    have : nuNF c q α 0 = 2 / ((Fintype.card (Tq c q) : ℝ) + 1) := by
      unfold nuNF; simp; ring
    rw [this, sub_pos, inv_eq_one_div, div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  refine ⟨min g 1, lt_min hgpos one_pos, min_le_right _ _, test0, ?_, trivial, ?_⟩
  · intro x
    unfold test0
    split_ifs <;> simp
  · have := dataNF_test_gap O c k q n α
    rw [← hg] at this
    rw [this, abs_of_pos hgpos]
    exact min_le_left _ _


/-- All hypotheses of `theorem7_cyclotomic` for the trivial output predicate `0 ≤ f` hold together
with the premise `Dist`, for all parameters with `m ≥ 1`. -/
theorem exists_world_NF (hPins : ∀ (Ω : Type) [Fintype Ω], Pinsker Ω) :
    ∃ (X : Data8) (Ce : ℝ), 0 < Ce ∧ X.toW.WorldOK ∧ X.toW.PinskerAll ∧ X.toW.GaussKL ∧
      X.toW.OutMonoW ∧ X.toW.InitOut ∧ X.toW.Prop22 Ce ∧ Smooth8 X ∧
      ∀ (c k q m : ℕ) (α : ℝ), 1 ≤ m → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ X.toW.Dist c k q α m δ := by
  refine ⟨dataNF (fun _ _ _ f => 0 ≤ f), 1, one_pos, dataNF_worldOK _, fun c k q m => hPins _,
    dataNF_gaussKL _, ?_, ?_, ?_, smooth8_NF _, fun c k q m α hm => dataNF_dist _ c k q m α hm⟩
  · intro c d ε₁ ε₂ f₁ f₂ _ hf h
    exact le_trans h hf
  · intro c d ε
    exact ⟨1, one_pos, zero_le_one⟩
  · intro c P _ s _ _ _ r sw _ hsw _ _
    exact (one_div_pos.2 hsw).le

/-- For every lattice datum, all hypotheses of `theorem7_cyclotomic` except the cited one-round
step hold: the concrete lattice output predicate in the cyclotomic world. -/
theorem lattice_hyps_NF (D : MlweJ.LatData) (hPins : ∀ (Ω : Type) [Fintype Ω], Pinsker Ω) :
    (dataNF D.OutW).toW.WorldOK ∧ (dataNF D.OutW).toW.PinskerAll ∧
      (dataNF D.OutW).toW.GaussKL ∧ (dataNF D.OutW).toW.OutMonoW ∧
      (dataNF D.OutW).toW.InitOut ∧ Smooth8 (dataNF D.OutW) :=
  ⟨dataNF_worldOK _, fun c k q m => hPins _, dataNF_gaussKL _,
    MlweJ.outMono D (dataNF D.OutW).toW, MlweJ.initOut' D (dataNF D.OutW).toW, smooth8_NF _⟩

/-- The concrete output predicate is not trivial: the factor `0` is never achieved. -/
theorem NF_out_zero_false (D : MlweJ.LatData) (c d : ℕ) (hd : 1 ≤ d) (ε : ℝ) :
    ¬ (dataNF D.OutW).toW.OutW c d ε 0 :=
  MlweJ.outL_zero_false _ hd ε

/-- Without `InitOut` the other hypotheses do not give it: with the empty output predicate all
the remaining hypotheses hold (the one-round step vacuously) while `InitOut` fails. -/
theorem NF_initOut_independent :
    (dataNF (fun _ _ _ _ => False)).toW.WorldOK ∧ (dataNF (fun _ _ _ _ => False)).toW.GaussKL ∧
    (dataNF (fun _ _ _ _ => False)).toW.OutMonoW ∧
    (∀ Ce, (dataNF (fun _ _ _ _ => False)).toW.Prop22 Ce) ∧
    Smooth8 (dataNF (fun _ _ _ _ => False)) ∧
    ¬ (dataNF (fun _ _ _ _ => False)).toW.InitOut := by
  refine ⟨dataNF_worldOK _, dataNF_gaussKL _, ?_, ?_, smooth8_NF _, ?_⟩
  · intro c d _ _ _ _ _ _ h; exact h
  · intro Ce c P _ s _ _ _ r sw _ _ _ h; exact h
  · intro h; obtain ⟨r, _, hr⟩ := h 0 0 0; exact hr

end U11T5
