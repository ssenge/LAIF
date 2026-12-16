import Mathlib
import MlweC
import MlweD
import MlweH2a
/-! Lemma 8, the probabilistic part, abstractly (part of `MlweH`).

The circuit `W` of Lemma 8 makes `(N+1) T` runs for the estimates of `v(S_0), ..., v(S_N)` and
`N k q T` runs for the classes.  One run is a random element of a finite type `Qt` (with law `μQ`),
and the value seen by `D` is a function of it.  All runs are independent (product measure);
the runs of the second kind use the hybrid index chosen by the first kind.  Given the three facts
that are not probabilistic (the acceptance probability `v` of the hybrids is an expectation under
`μQ`, the hybrids differ by `δ` at the ends and by `δ/40` in the last step, and the run for the
class `g` has expectation `v(i)` for the correct class and `v(i+1)` otherwise), the circuit finds the
secret with probability at least `3/4` (`lemma8_abstract`). -/
open Real MeasureTheory ProbabilityTheory MlweD

namespace MlweH

section Abstract

variable {Qt : Type} [Fintype Qt] [MeasurableSpace Qt] [DiscreteMeasurableSpace Qt]
  (μQ : Measure Qt) [IsProbabilityMeasure μQ]

/-- Mean of `T` coordinates `(j₀, t)` of a product of `μQ`. -/
theorem pi_estimate {ι₀ : Type} [Fintype ι₀] {N k q : ℕ} {δ : ℝ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hq : 1 ≤ q) (hδ : 0 < δ) (j₀ : ι₀) (Xf : Qt → ℝ) (hb : ∀ x, Xf x ∈ Set.Icc (0 : ℝ) 1)
    (target : ℝ) (htr : |(∫ x, Xf x ∂μQ) - target| ≤ δ / (100 * N)) :
    (Measure.pi (fun _ : ι₀ × Fin (T8 N k q δ) => μQ)).real
      {ω | eta1 N δ < |(∑ t, Xf (ω (j₀, t))) / (T8 N k q δ : ℝ) - target|} ≤
      1 / (8 * N * k * q) := by
  set μpi := Measure.pi (fun _ : ι₀ × Fin (T8 N k q δ) => μQ) with hμpi
  have hT := T8_pos hN hk hq hδ
  have hind0 : iIndepFun (fun (j : ι₀ × Fin (T8 N k q δ)) (ω : ι₀ × Fin (T8 N k q δ) → Qt) =>
      Xf (ω j)) μpi := iIndepFun_pi (fun _ => ((Measurable.of_discrete (f := Xf))).aemeasurable)
  have hind : iIndepFun (fun (t : Fin (T8 N k q δ)) (ω : ι₀ × Fin (T8 N k q δ) → Qt) =>
      Xf (ω (j₀, t))) μpi :=
    hind0.precomp (g := fun t => (j₀, t)) (fun a b h => by simpa using h)
  have hint : ∀ t, ∫ ω, Xf (ω (j₀, t)) ∂μpi = ∫ x, Xf x ∂μQ := by
    intro t
    have h := (measurePreserving_eval (fun _ : ι₀ × Fin (T8 N k q δ) => μQ) (j₀, t)).map_eq
    calc ∫ ω, Xf (ω (j₀, t)) ∂μpi
        = ∫ x, Xf x ∂(Measure.map (fun ω : ι₀ × Fin (T8 N k q δ) → Qt => ω (j₀, t)) μpi) :=
          (integral_map (measurable_pi_apply _).aemeasurable
            ((Measurable.of_discrete (f := Xf))).aestronglyMeasurable).symm
      _ = ∫ x, Xf x ∂μQ := by rw [show (fun ω : ι₀ × Fin (T8 N k q δ) → Qt => ω (j₀, t)) =
            Function.eval (j₀, t) from rfl, h]
  have hmeas : ∀ t : Fin (T8 N k q δ), Measurable (fun ω : ι₀ × Fin (T8 N k q δ) → Qt => Xf (ω (j₀, t))) :=
    fun t => (Measurable.of_discrete (f := Xf)).comp (measurable_pi_apply _)
  have hbd : ∀ (t : Fin (T8 N k q δ)) (ω : ι₀ × Fin (T8 N k q δ) → Qt), Xf (ω (j₀, t)) ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ω => hb _
  have htr' : |(∑ t : Fin (T8 N k q δ), ∫ ω, Xf (ω (j₀, t)) ∂μpi) / (T8 N k q δ : ℝ) - target| ≤
      δ / (100 * N) := by
    simp only [hint, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hTr : (T8 N k q δ : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    rw [mul_div_cancel_left₀ _ hTr]
    exact htr
  have h1 := estimate_prob_fin (μ := μpi) hN hk hq hδ (fun t ω => Xf (ω (j₀, t))) hmeas hbd hind target htr'
  exact h1


/-! ### The circuit -/

variable {N k q : ℕ} {δ : ℝ} {S G : Type} [Fintype G] [DecidableEq G]

/-- Index types of the runs. -/
abbrev JV (N k q : ℕ) (δ : ℝ) := Fin (N + 1) × Fin (T8 N k q δ)
abbrev JP (N k q : ℕ) (δ : ℝ) (G : Type) := (Fin N × Fin k × G) × Fin (T8 N k q δ)

/-- Estimate of `v(S_i)`: the mean of the runs of the first kind at the hybrid `i`. -/
noncomputable def avgV (Xv : Fin (N + 1) → Qt → ℝ) (ω : JV N k q δ → Qt) (i : ℕ) : ℝ :=
  if h : i < N + 1 then (∑ t, Xv ⟨i, h⟩ (ω (⟨i, h⟩, t))) / (T8 N k q δ : ℝ) else 0

/-- The index `i0` of the largest estimated gap. -/
noncomputable def idxOf (hN : 1 ≤ N) (vhf : ℕ → ℝ) : Fin N :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun i : Fin N => |vhf i - vhf (i + 1)|) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)

lemma idxOf_spec (hN : 1 ≤ N) (vhf : ℕ → ℝ) :
    ∀ i : Fin N, |vhf i - vhf (i + 1)| ≤
      |vhf (idxOf hN vhf) - vhf ((idxOf hN vhf : Fin N) + 1)| := fun i =>
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun i : Fin N => |vhf i - vhf (i + 1)|) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)).2 i
    (Finset.mem_univ _)

/-- Estimate of the acceptance probability of the run for the class `g`. -/
noncomputable def avgP (hN : 1 ≤ N) (Xv : Fin (N + 1) → Qt → ℝ)
    (Xp : Fin N → Fin N × Fin k × G → Qt → ℝ)
    (ω : (JV N k q δ → Qt) × (JP N k q δ G → Qt)) (a : Fin N) (l : Fin k) (g : G) : ℝ :=
  (∑ t, Xp (idxOf hN (avgV Xv ω.1)) (a, l, g) (ω.2 ((a, l, g), t))) / (T8 N k q δ : ℝ)

/-- Decoding: the secret whose classes are the declared ones (if any). -/
noncomputable def decode [Nonempty S] (cls : S → Fin N → Fin k → G) (vi vi1 : ℝ)
    (phf : Fin N → Fin k → G → ℝ) : S :=
  open Classical in
  if h : ∃ s' : S, ∀ a l g, (|phf a l g - vi| < |phf a l g - vi1| ↔ g = cls s' a l)
  then Classical.choose h else Classical.arbitrary S


open Classical in
/-- **Lemma 8, abstract probabilistic core**: in the product space of all runs, the circuit finds
the secret with probability at least `3/4`. -/
theorem lemma8_abstract [Nonempty S] (hN : 1 ≤ N) (hk : 1 ≤ k) (hq : 2 ≤ q) {m : ℕ} (hm : 0 < m)
    (hδ : 0 < δ) (hG : Fintype.card G = q) (cls : S → Fin N → Fin k → G)
    (hcls : Function.Injective cls) (secret : S)
    (Xv : Fin (N + 1) → Qt → ℝ) (hXv : ∀ i x, Xv i x ∈ Set.Icc (0 : ℝ) 1)
    (Xp : Fin N → Fin N × Fin k × G → Qt → ℝ) (hXp : ∀ i j x, Xp i j x ∈ Set.Icc (0 : ℝ) 1)
    (v : ℕ → ℝ) (hv : ∀ i : Fin (N + 1), ∫ x, Xv i x ∂μQ = v i) (u : ℝ)
    (hdist : δ ≤ |v 0 - u|) (hclose : |v N - u| ≤ m * (δ / (20 * m) / 2))
    (hpv : ∀ (i : Fin N) (a : Fin N) (l : Fin k) (g : G),
      ∫ x, Xp i (a, l, g) x ∂μQ = if g = cls secret a l then v i else v (i + 1)) :
    3 / 4 ≤ ((Measure.pi (fun _ : JV N k q δ => μQ)).prod
        (Measure.pi (fun _ : JP N k q δ G => μQ))).real
      {ω | decode cls (avgV Xv ω.1 (idxOf hN (avgV Xv ω.1)))
        (avgV Xv ω.1 (idxOf hN (avgV Xv ω.1) + 1)) (avgP hN Xv Xp ω) = secret} := by
  set μV := Measure.pi (fun _ : JV N k q δ => μQ) with hμV
  set μP := Measure.pi (fun _ : JP N k q δ G => μQ) with hμP
  have hN1 : (1 : ℕ) ≤ N := hN
  refine lemma8_core (μ := μV.prod μP)
    (N := N) (k := k) (q := q) (m := m) (δ := δ) (S := S) (G := G)
    { v := v
      u := u
      hdist := hdist
      hclose := hclose
      vh := fun ω => avgV Xv ω.1
      i0 := fun ω => (idxOf hN (avgV Xv ω.1) : ℕ)
      hi0 := ?_
      secret := secret
      cls := cls
      cls_inj := hcls
      hG := hG
      ph := fun ω => avgP hN Xv Xp ω
      pv := fun ω a l g => ∫ x, Xp (idxOf hN (avgV Xv ω.1)) (a, l, g) x ∂μQ
      hpv := fun ω a l g => hpv _ a l g
      out := fun ω => decode cls (avgV Xv ω.1 (idxOf hN (avgV Xv ω.1)))
        (avgV Xv ω.1 (idxOf hN (avgV Xv ω.1) + 1)) (avgP hN Xv Xp ω)
      hout := ?_
      hbadV := ?_
      hbadP := ?_ } hN hk hq hm hδ
  · intro ω
    refine ⟨(idxOf hN (avgV Xv ω.1)).2, fun i hi => ?_⟩
    exact idxOf_spec hN (avgV Xv ω.1) ⟨i, hi⟩
  · intro ω s' hs'
    have hex : ∃ s'' : S, ∀ a l g, (|avgP hN Xv Xp ω a l g - avgV Xv ω.1 (idxOf hN (avgV Xv ω.1))| <
        |avgP hN Xv Xp ω a l g - avgV Xv ω.1 (idxOf hN (avgV Xv ω.1) + 1)| ↔ g = cls s'' a l) :=
      ⟨s', hs'⟩
    simp only [decode, dif_pos hex]
    have hsp := Classical.choose_spec hex
    apply hcls
    funext a l
    have h1 := (hs' a l (cls s' a l)).2 rfl
    exact ((hsp a l (cls s' a l)).1 h1).symm
  · intro i
    refine ⟨MeasurableSet.of_discrete, ?_⟩
    have hset : {ω : (JV N k q δ → Qt) × (JP N k q δ G → Qt) |
        eta1 N δ < |avgV Xv ω.1 (i : ℕ) - v (i : ℕ)|} =
        Prod.fst ⁻¹' {ω₁ : JV N k q δ → Qt | eta1 N δ <
          |(∑ t, Xv i (ω₁ (i, t))) / (T8 N k q δ : ℝ) - v (i : ℕ)|} := by
      ext ω
      have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.2
      simp [avgV, hi]
    rw [hset, (measurePreserving_fst (μ := μV) (ν := μP)).measureReal_preimage
      MeasurableSet.of_discrete.nullMeasurableSet]
    refine pi_estimate μQ hN hk (by omega) hδ i (Xv i) (hXv i) (v i) ?_
    rw [hv i, sub_self, abs_zero]
    positivity
  · intro a l g
    refine ⟨MeasurableSet.of_discrete, ?_⟩
    have hc : 0 ≤ 1 / (8 * (N : ℝ) * k * q) := by positivity
    rw [measureReal_def]
    have hE : MeasurableSet {ω : (JV N k q δ → Qt) × (JP N k q δ G → Qt) |
        eta1 N δ < |avgP hN Xv Xp ω a l g -
          ∫ x, Xp (idxOf hN (avgV Xv ω.1)) (a, l, g) x ∂μQ|} := MeasurableSet.of_discrete
    rw [Measure.prod_apply hE]
    have hb : ∀ ω₁ : JV N k q δ → Qt, μP (Prod.mk ω₁ ⁻¹' {ω : (JV N k q δ → Qt) × (JP N k q δ G → Qt) |
        eta1 N δ < |avgP hN Xv Xp ω a l g -
          ∫ x, Xp (idxOf hN (avgV Xv ω.1)) (a, l, g) x ∂μQ|}) ≤
        ENNReal.ofReal (1 / (8 * (N : ℝ) * k * q)) := by
      intro ω₁
      have := pi_estimate μQ (ι₀ := Fin N × Fin k × G) (q := q) hN hk (by omega) hδ (a, l, g)
        (Xp (idxOf hN (avgV Xv ω₁)) (a, l, g)) (hXp _ _)
        (∫ x, Xp (idxOf hN (avgV Xv ω₁)) (a, l, g) x ∂μQ)
        (by rw [sub_self, abs_zero]; positivity)
      rw [← MeasureTheory.ofReal_measureReal (μ := μP) (by finiteness)]
      exact ENNReal.ofReal_le_ofReal this
    calc (∫⁻ ω₁, μP (Prod.mk ω₁ ⁻¹' _) ∂μV).toReal ≤
        (∫⁻ _ω₁, ENNReal.ofReal (1 / (8 * (N : ℝ) * k * q)) ∂μV).toReal :=
          ENNReal.toReal_mono (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top) (lintegral_mono hb)
      _ = 1 / (8 * (N : ℝ) * k * q) := by
          rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal hc]

end Abstract
end MlweH
