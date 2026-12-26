import LVUnique.MainA
import LVUnique.CondDet
import LVUnique.Shell

/-!
# The first moment of one support

For a community of `n + 2` among `S` species the binomial coefficient times the integral over one scale `u` is exponentially small,
uniformly in `u` with a Gaussian factor. Integration over `u` bounds the first moment of one support.
-/

namespace LVUnique

open Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open private Phi_deriv Phi_pos Phi_mono Phi_neg from LVUnique.Exponent

noncomputable section

namespace MomentBound

open CondProof GapProof

variable {n S : ℕ} {K u δ : ℝ} {b : Fin (n + 2) → ℝ}

/-- The Gaussian integral over the shell with the mean negative part of the determinant. -/
def shellInt (K : ℝ) (S : ℕ) (u : ℝ) (b : Fin (n + 2) → ℝ) : ℝ≥0∞ :=
  ∫⁻ y in shell K S (n + 2), shellDens u y * negDet n S K (cosim y b)

/-- The binomial coefficient times the probability that the absent species cannot invade. -/
def binWeight (S k : ℕ) (u : ℝ) : ℝ := S.choose k * Phi (-u) ^ (S - k)

lemma binWeight_nonneg (S k : ℕ) (u : ℝ) : 0 ≤ binWeight S k u :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Phi_pos _).le _)

lemma cosim_mem (hS : 0 < S) (hK : 0 < K) (hb : ∀ i, b i ∈ Icc 1 (1 + δ)) {y : Fin (n + 2) → ℝ}
    (hy : y ∈ shell K S (n + 2)) : 0 ≤ cosim y b ∧ cosim y b ≤ 1 := by
  have hb0 (i) : 0 < b i := one_pos.trans_le (hb i).1
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (mul_pos (hy.1 i) (hb0 i)).le) (by positivity), ?_⟩
  have h := cosim_sq_le (Real.sqrt_pos.mp (shell_pos hS hK hy)) (SplitProof.dot_pos (by omega) hb0)
  exact (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h)).2

/-- A bound of the mean negative part on a part of the shell factors out. -/
lemma shell_part {A : Set (Fin (n + 2) → ℝ)} (hA : MeasurableSet A) {X N : ℝ} (hX : 0 ≤ X)
    (h1 : ∫⁻ y in A, shellDens u y ≤ ENNReal.ofReal X) (h2 : ∀ y ∈ A, negDet n S K (cosim y b) ≤ ENNReal.ofReal N) :
    ∫⁻ y in A, shellDens u y * negDet n S K (cosim y b) ≤ ENNReal.ofReal (X * N) := by
  calc _ ≤ ∫⁻ y in A, shellDens u y * ENNReal.ofReal N :=
        setLIntegral_mono' hA fun y hy => mul_le_mul' le_rfl (h2 y hy)
    _ = (∫⁻ y in A, shellDens u y) * ENNReal.ofReal N := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal X * ENNReal.ofReal N := mul_le_mul' h1 le_rfl
    _ = _ := (ENNReal.ofReal_mul hX).symm

lemma pow_eq_exp {a : ℝ} (ha : 0 < a) (k : ℕ) : a ^ k = Real.exp (k * Real.log a) := by
  rw [Real.exp_nat_mul, Real.exp_log ha]

/-- The bound with a tilt, in terms of the exponent `T`. -/
lemma tilt_case (hk : n + 2 ≤ S) (hK : 0 < K) (hb : ∀ i, b i ∈ Icc 1 (1 + δ)) {θ : ℝ} (hθ : θ < 1 / 2) (u : ℝ) :
    ENNReal.ofReal (binWeight S (n + 2) u) * shellInt K S u b ≤
      ENNReal.ofReal (Real.exp (1 / K ^ 2) * √(n + 2) * Real.exp (S * T K θ u ((n + 2 : ℝ) / S))) := by
  have hS : 0 < S := by omega
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hL := L_pos' hθ u
  have h := shell_part (u := u) (b := b) (K := K) (S := S) shell_meas
    (mul_nonneg (by positivity) (pow_nonneg hL.le _)) (shell_tilt hS hK hθ u)
    (fun y hy => negDet_le hS hK (cosim_mem hS hK hb hy).1 (cosim_mem hS hK hb hy).2)
  refine (mul_le_mul' le_rfl h).trans ?_
  rw [← ENNReal.ofReal_mul (binWeight_nonneg _ _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := choose_exp hk
  have hcast : ((n + 2 : ℕ) : ℝ) = n + 2 := by push_cast; ring
  rw [hcast] at hc
  have hP := Phi_pos (-u)
  have e1 : (S : ℝ) * ((n + 2 : ℝ) / S) = n + 2 := by field_simp
  have e2 : ((S - (n + 2) : ℕ) : ℝ) = S * (1 - (n + 2 : ℝ) / S) := by
    rw [Nat.cast_sub hk, hcast, mul_sub, mul_one, e1]
  have eT : Real.exp (S * T K θ u ((n + 2 : ℝ) / S)) =
      Real.exp (S * Real.binEntropy ((n + 2 : ℝ) / S)) * Phi (-u) ^ (S - (n + 2)) * L θ u ^ (n + 2) *
        Real.exp (-(θ * S / K ^ 2)) * Real.exp (S * D K (K ^ 2 * ((n + 2 : ℝ) / S))) := by
    rw [pow_eq_exp hP, pow_eq_exp hL, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, e2, hcast]
    congr 1
    unfold T
    linear_combination Real.log (L θ u) * e1
  rw [eT, binWeight]
  have hrest : 0 ≤ Phi (-u) ^ (S - (n + 2)) * (Real.exp (1 / K ^ 2) * Real.exp (-(θ * S / K ^ 2)) * L θ u ^ (n + 2) *
      (√(n + 2) * Real.exp (S * D K (K ^ 2 * ((n + 2 : ℝ) / S))))) := by positivity
  calc _ = (S.choose (n + 2) : ℝ) * (Phi (-u) ^ (S - (n + 2)) * (Real.exp (1 / K ^ 2) * Real.exp (-(θ * S / K ^ 2)) *
        L θ u ^ (n + 2) * (√(n + 2) * Real.exp (S * D K (K ^ 2 * ((n + 2 : ℝ) / S)))))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hrest
    _ = _ := by ring

lemma L_zero' (u : ℝ) : L 0 u = Phi u := by
  rw [L_closed (θ := 0) (by norm_num)]
  simp

/-- The bound near the zero of the exponent. -/
lemma box_case (hk : n + 2 ≤ S) (hK : 0 < K) (hu : 0 < u) (hδ1 : δ ≤ 1) (hb : ∀ i, b i ∈ Icc 1 (1 + δ))
    {m0 a N : ℝ} (hm0 : 0 ≤ m0) (ha : 0 < a) (hka : a ≤ (n + 2 : ℝ) / S) (hD : K ^ 2 * ((n + 2 : ℝ) / S) ≤ 1)
    (hm : 8 * m0 ≤ K * u * √a) (hN : 0 ≤ N)
    (hsmall : ∀ m, m0 ≤ m → m ≤ 1 → negDet n S K m ≤ ENNReal.ofReal (√(n + 2) * N)) :
    ENNReal.ofReal (binWeight S (n + 2) u) * shellInt K S u b ≤
      ENNReal.ofReal (√(n + 2) * (Real.exp (-(a * u ^ 2 / 4) * S) + Real.exp (1 / K ^ 2) * N)) := by
  have hS : 0 < S := by omega
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hcast : ((n + 2 : ℕ) : ℝ) = n + 2 := by push_cast; ring
  have hw := Phi_binomial hk u
  have hP := Phi_pos u
  have hD0 : D K (K ^ 2 * ((n + 2 : ℝ) / S)) = 0 := if_neg (not_lt.mpr hD)
  have hB : MeasurableSet {y : Fin (n + 2) → ℝ | cosim y b < m0} := measurableSet_lt (cosim_meas b) measurable_const
  have h1 := shell_part (u := u) (b := b) (K := K) (S := S) (shell_meas.inter hB)
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (pow_nonneg hP.le _)))
    (shell_flat hK hm0 hu.le hδ1 hb)
    (fun y hy => negDet_le hS hK (cosim_mem hS hK hb hy.1).1 (cosim_mem hS hK hb hy.1).2)
  have h2 := shell_part (u := u) (b := b) (K := K) (S := S) (shell_meas.diff hB)
    (mul_nonneg (by positivity) (pow_nonneg (L_pos' (θ := 0) (by norm_num) u).le _))
    ((lintegral_mono_set diff_subset).trans (shell_tilt (θ := 0) hS hK (by norm_num) u))
    (fun y hy => hsmall _ (not_lt.mp hy.2) (cosim_mem hS hK hb hy.1).2)
  have hsum := (le_of_eq (lintegral_inter_add_diff (fun y => shellDens u y * negDet n S K (cosim y b))
    (shell K S (n + 2)) hB).symm).trans (add_le_add h1 h2)
  refine (mul_le_mul' le_rfl hsum).trans ?_
  rw [hD0, mul_zero, Real.exp_zero, mul_one, L_zero', hcast, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (binWeight_nonneg _ _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : 2 * u * m0 * (√S / K) * √((n : ℝ) + 2) + -(((n : ℝ) + 2) * u ^ 2 / 2) ≤ -(a * u ^ 2 / 4) * S := by
    have hk0 : (0 : ℝ) < n + 2 := by positivity
    have hq := Real.sq_sqrt hk0.le
    have hsa : √a * √S ≤ √((n : ℝ) + 2) := by
      rw [← Real.sqrt_mul ha.le]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ hs).mp hka)
    have h3 : m0 * (√S / K) ≤ u * √((n : ℝ) + 2) / 8 := by
      have h4 : 8 * (m0 * (√S / K)) ≤ u * (√a * √S) := by
        calc _ = 8 * m0 * (√S / K) := by ring
          _ ≤ K * u * √a * (√S / K) := mul_le_mul_of_nonneg_right hm (by positivity)
          _ = _ := by field_simp
      have h5 := mul_le_mul_of_nonneg_left hsa hu.le
      linarith
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * u * √((n : ℝ) + 2))
    have h7 : 2 * u * √((n : ℝ) + 2) * (u * √((n : ℝ) + 2) / 8) = ((n : ℝ) + 2) * u ^ 2 / 4 := by
      calc _ = √((n : ℝ) + 2) ^ 2 * u ^ 2 / 4 := by ring
        _ = _ := by rw [hq]
    have h8 : a * S ≤ n + 2 := (le_div_iff₀ hs).mp hka
    have h9 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ u ^ 2 / 4)
    rw [h7] at h6
    linarith
  have hE := Real.exp_le_exp.mpr hexp
  rw [Real.exp_add] at hE
  have hw0 : 0 ≤ binWeight S (n + 2) u * Phi u ^ (n + 2) :=
    mul_nonneg (binWeight_nonneg _ _ _) (pow_nonneg hP.le _)
  have hw1 : binWeight S (n + 2) u * Phi u ^ (n + 2) ≤ 1 := by
    refine le_trans (le_of_eq ?_) hw
    rw [binWeight]
    ring
  have hz : Real.exp (-(0 * S / K ^ 2)) = 1 := by simp
  rw [hz, mul_one]
  have hR : 0 ≤ √((n : ℝ) + 2) * (Real.exp (-(a * u ^ 2 / 4) * S) + Real.exp (1 / K ^ 2) * N) := by positivity
  calc _ = (binWeight S (n + 2) u * Phi u ^ (n + 2)) * (√((n : ℝ) + 2) *
        (Real.exp (2 * u * m0 * (√S / K) * √((n : ℝ) + 2)) * Real.exp (-(((n : ℝ) + 2) * u ^ 2 / 2)) +
          Real.exp (1 / K ^ 2) * N)) := by ring
    _ ≤ (binWeight S (n + 2) u * Phi u ^ (n + 2)) * (√((n : ℝ) + 2) *
        (Real.exp (-(a * u ^ 2 / 4) * S) + Real.exp (1 / K ^ 2) * N)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hE le_rfl) (Real.sqrt_nonneg _)) hw0
    _ ≤ _ := mul_le_of_le_one_left hR hw1

/-- The integrand over the scales is exponentially small in the number of species, with a Gaussian factor in the scale. -/
lemma scale_bound (hK : 0 < K) (hK2 : K < √2) :
    ∃ C > 0, ∃ c > 0, ∀ (n S : ℕ), n + 2 ≤ S → ∀ δ ≤ (1 : ℝ), ∀ b : Fin (n + 2) → ℝ, (∀ i, b i ∈ Icc 1 (1 + δ)) →
      ∀ u > 0, ENNReal.ofReal (binWeight S (n + 2) u) * shellInt K S u b ≤
        ENNReal.ofReal (√(n + 2) * (C * Real.exp (-(c * (1 + u ^ 2) * S)))) := by
  obtain ⟨u₀, ⟨hu₀, hF⟩, -⟩ := F_root hK hK2
  obtain ⟨hu₀, hsub⟩ := root_subcritical hK hK2 hu₀ hF
  let α₀ := Phi u₀
  have hα₀ : 0 < α₀ := Phi_pos u₀
  have hKs : 0 < K ^ 2 := by positivity
  -- the box: `K² α` stays below `β = (1 + K² α₀) / 2 < 1`
  let β := (1 + K ^ 2 * α₀) / 2
  have hsub' : K ^ 2 * α₀ < 1 := hsub
  have hβ0 : 0 ≤ β := by
    change 0 ≤ (1 + K ^ 2 * α₀) / 2
    positivity
  have hβ1 : β < 1 := by unfold β; linarith
  let r := min (u₀ / 2) (min (α₀ / 2) ((1 - K ^ 2 * α₀) / (2 * K ^ 2)))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (div_pos (by linarith) (by positivity)))
  have hr1 : r ≤ u₀ / 2 := min_le_left _ _
  have hr2 : r ≤ α₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : K ^ 2 * (α₀ + r) ≤ β := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * K ^ 2)).mp ((min_le_right (u₀ / 2) _).trans (min_le_right _ _) : r ≤ _)
    unfold β
    linarith
  let U := √(8 * (3 + 1 / (2 * K ^ 2)))
  have hU : 0 ≤ U := Real.sqrt_nonneg _
  obtain ⟨η, hη, hgap⟩ := exponent_gap hK hK2 hu₀.le hF hr U
  let a := α₀ / 2
  have ha : 0 < a := half_pos hα₀
  let m0 := min 1 (K * (u₀ / 2) * √a / 8)
  have hm0 : 0 < m0 := lt_min one_pos (by positivity)
  have hτ1 : √β < 1 := by rw [Real.sqrt_lt' one_pos, one_pow]; exact hβ1
  obtain ⟨C₀, hC₀, c₀, hc₀, hsmall⟩ := negDet_small hK hK2.le hm0 (min_le_left _ _) (Real.sqrt_nonneg β) hτ1
  let ρ := a * (u₀ / 2) ^ 2 / 4
  have hρ : 0 < ρ := by
    change 0 < a * (u₀ / 2) ^ 2 / 4
    positivity
  let κ := min η (min ρ (min c₀ (1 / 8)))
  have hκ : 0 < κ := lt_min hη (lt_min hρ (lt_min hc₀ (by norm_num)))
  have hκ1 : κ ≤ η := min_le_left _ _
  have hκ2 : κ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ ≤ c₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ4 : κ ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let c := κ / (1 + U ^ 2)
  have hc : 0 < c := div_pos hκ (by positivity)
  have hcκ : c ≤ κ := div_le_self hκ.le (by linarith [sq_nonneg U])
  let E := Real.exp (1 / K ^ 2)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨E + 1 + E * C₀, by positivity, c, hc, fun n S hk δ hδ1 b hb u hu => ?_⟩
  have hS : 0 < S := by omega
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hroot : 0 ≤ √((n : ℝ) + 2) := Real.sqrt_nonneg _
  let X := Real.exp (-(c * (1 + u ^ 2) * S))
  have hX : 0 < X := Real.exp_pos _
  have hrate {v : ℝ} (hv : c * (1 + u ^ 2) ≤ v) : Real.exp (-(v * S)) ≤ X :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hv hs.le))
  have hbig {Y : ℝ} (hY : Y ≤ E * X) : E * √((n : ℝ) + 2) * (Y / E) ≤ √((n : ℝ) + 2) * ((E + 1 + E * C₀) * X) := by
    have h1 : E * √((n : ℝ) + 2) * (Y / E) = √((n : ℝ) + 2) * Y := by field_simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left (hY.trans (mul_le_mul_of_nonneg_right ?_ hX.le)) hroot
    linarith [mul_pos hE hC₀]
  have htilt {θ v : ℝ} (hθ : θ < 1 / 2) (hT : T K θ u ((n + 2 : ℝ) / S) ≤ -v) (hv : c * (1 + u ^ 2) ≤ v) :
      ENNReal.ofReal (binWeight S (n + 2) u) * shellInt K S u b ≤
        ENNReal.ofReal (√(n + 2) * ((E + 1 + E * C₀) * X)) := by
    refine (tilt_case hk hK hb hθ u).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Real.exp (S * T K θ u ((n + 2 : ℝ) / S)) ≤ X := by
      refine le_trans (Real.exp_le_exp.mpr ?_) (hrate hv)
      have := mul_le_mul_of_nonneg_left hT hs.le
      linarith
    have h2 := hbig (mul_le_mul_of_nonneg_left h1 hE.le)
    rwa [mul_div_cancel_left₀ _ hE.ne'] at h2
  have hα : ((n + 2 : ℝ) / S) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hs).mpr ?_⟩
    exact_mod_cast hk
  rcases le_or_gt U u with hUu | hUu
  · refine htilt (θ := -(1 / 2)) (v := 1 + u ^ 2 / 8) (by norm_num) ?_ ?_
    · have := exponent_large hK hK2 hα hUu
      linarith
    · have := mul_le_mul_of_nonneg_right (hcκ.trans hκ4) (by positivity : 0 ≤ 1 + u ^ 2)
      linarith
  have huU : c * (1 + u ^ 2) ≤ κ := by
    have h1 : u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hu.le hUu.le 2
    calc _ ≤ c * (1 + U ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ = κ := div_mul_cancel₀ _ (by positivity)
  by_cases hout : r ≤ |u - u₀| ∨ r ≤ |(n + 2 : ℝ) / S - α₀|
  · obtain ⟨θ, hθ, hT⟩ := hgap u ⟨hu.le, hUu.le⟩ _ hα hout
    exact htilt (by linarith [hθ.2]) hT (huU.trans hκ1)
  rw [not_or, not_le, not_le] at hout
  have hu1 : u₀ / 2 ≤ u := by linarith [(abs_lt.mp hout.1).1]
  have ha1 : a ≤ (n + 2 : ℝ) / S := by
    change α₀ / 2 ≤ _
    linarith [(abs_lt.mp hout.2).1]
  have hβ : K ^ 2 * ((n + 2 : ℝ) / S) ≤ β :=
    (mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hout.2).2]) hKs.le).trans hr3
  have hsize : K ^ 2 * (n + 2 : ℝ) ≤ √β ^ 2 * S := by
    rw [Real.sq_sqrt hβ0]
    rw [← mul_div_assoc] at hβ
    exact (div_le_iff₀ hs).mp hβ
  have hm : 8 * m0 ≤ K * u * √a := by
    have h1 : m0 ≤ K * (u₀ / 2) * √a / 8 := min_le_right _ _
    have h2 : K * (u₀ / 2) * √a ≤ K * u * √a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu1 hK.le) (Real.sqrt_nonneg _)
    linarith
  refine (box_case (N := C₀ * Real.exp (-c₀ * S)) hk hK hu hδ1 hb hm0.le ha ha1 (hβ.trans hβ1.le) hm (by positivity)
    (hsmall n S hS hk hsize)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hroot))
  have h1 : Real.exp (-(a * u ^ 2 / 4) * S) ≤ X := by
    rw [neg_mul]
    refine hrate (huU.trans (hκ2.trans ?_))
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu1 2) ha.le
    change a * (u₀ / 2) ^ 2 / 4 ≤ _
    linarith
  have h2 : Real.exp (-c₀ * S) ≤ X := by
    rw [neg_mul]
    exact hrate (huU.trans hκ3)
  have h3 : E * (C₀ * Real.exp (-c₀ * S)) ≤ E * (C₀ * X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC₀.le) hE.le
  have h4 : 0 ≤ E * X := by positivity
  change _ + E * (C₀ * Real.exp (-c₀ * S)) ≤ (E + 1 + E * C₀) * X
  linarith

end MomentBound

open MomentBound in
/-- The first moment of one support of at least two species, times the number of supports of that size, is exponentially small. -/
theorem support_bound {K : ℝ} (hK : 0 < K) (hK2 : K < √2) :
    ∃ C > 0, ∃ c > 0, ∃ δ > 0, ∀ n S : ℕ, n + 2 ≤ S → ∀ b : Fin (n + 2) → ℝ, (∀ i, b i ∈ Icc 1 (1 + δ)) →
      ENNReal.ofReal (S.choose (n + 2)) * psi K S (outWeight K S) b ≤
        ENNReal.ofReal (C * S * √(n + 2) * Real.exp (-(c * S))) := by
  obtain ⟨C, hC, c, hc, h⟩ := scale_bound hK hK2
  let δ := min 1 (c * K / 2)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ c * K / 2 := min_le_right _ _
  let I := √(Real.pi / (c / 2))
  have hI : 0 < I := Real.sqrt_pos.mpr (by positivity)
  refine ⟨2 * Real.exp 2 * K * C * I, by positivity, c / 2, by positivity, δ, hδ, fun n S hk b hb => ?_⟩
  have hS : 0 < S := by omega
  have hs : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hs0 : (0 : ℝ) < S := by linarith
  let A := 2 * Real.exp 2 * K * C * S * √(n + 2) * Real.exp (-(c / 2 * S))
  have hA : 0 ≤ A := by
    simp only [A]
    positivity
  have hint := integrable_exp_neg_mul_sq (b := c / 2) (by positivity)
  calc
    _ ≤ ENNReal.ofReal (S.choose (n + 2)) * ∫⁻ u in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * Real.exp 2 * K * S * Real.exp (δ * u * S / K) * Phi (-u) ^ (S - (n + 2))) *
          shellInt K S u b := mul_le_mul' le_rfl (psi_le_shell hS hk hK hδ.le hδ1 hb)
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (S.choose (n + 2)) *
        (ENNReal.ofReal (2 * Real.exp 2 * K * S * Real.exp (δ * u * S / K) * Phi (-u) ^ (S - (n + 2))) *
          shellInt K S u b) := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (A * Real.exp (-(c / 2) * u ^ 2)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
      have hu : 0 < u := hu
      let Z := 2 * Real.exp 2 * K * S * Real.exp (δ * u * S / K)
      have hZ : 0 ≤ Z := by
        simp only [Z]
        positivity
      have hP : 0 ≤ Phi (-u) ^ (S - (n + 2)) := pow_nonneg (Phi_pos _).le _
      have e : ENNReal.ofReal (S.choose (n + 2)) * (ENNReal.ofReal (Z * Phi (-u) ^ (S - (n + 2))) * shellInt K S u b) =
          ENNReal.ofReal Z * (ENNReal.ofReal (binWeight S (n + 2) u) * shellInt K S u b) := by
        rw [binWeight, ENNReal.ofReal_mul hZ, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        ring
      change ENNReal.ofReal (S.choose (n + 2)) *
        (ENNReal.ofReal (Z * Phi (-u) ^ (S - (n + 2))) * shellInt K S u b) ≤ _
      rw [e]
      refine (mul_le_mul' le_rfl (h n S hk δ hδ1 b hb u hu)).trans ?_
      rw [← ENNReal.ofReal_mul hZ]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : δ * u * S / K + -(c * (1 + u ^ 2) * S) ≤ -(c / 2 * S) + -(c / 2) * u ^ 2 := by
        have h1 : δ * u * S / K ≤ c / 2 * u * S := by
          rw [div_le_iff₀ hK]
          have := mul_le_mul_of_nonneg_right hδ2 (by positivity : 0 ≤ u * S)
          linarith
        have h2 : 0 ≤ c * S * (1 - u) ^ 2 := by positivity
        have h3 : 0 ≤ c * u ^ 2 * (S - 1) := mul_nonneg (by positivity) (by linarith)
        have h4 : 0 ≤ c * S := by positivity
        have h5 : 0 ≤ c * u ^ 2 * S := by positivity
        nlinarith
      have hE := Real.exp_le_exp.mpr hexp
      rw [Real.exp_add, Real.exp_add] at hE
      calc _ = 2 * Real.exp 2 * K * C * S * √(n + 2) *
            (Real.exp (δ * u * S / K) * Real.exp (-(c * (1 + u ^ 2) * S))) := by
              simp only [Z]
              ring
        _ ≤ 2 * Real.exp 2 * K * C * S * √(n + 2) * (Real.exp (-(c / 2 * S)) * Real.exp (-(c / 2) * u ^ 2)) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
        _ = _ := by
          simp only [A]
          ring
    _ ≤ ∫⁻ u : ℝ, ENNReal.ofReal (A * Real.exp (-(c / 2) * u ^ 2)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (A * √(Real.pi / (c / 2))) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul A) (Filter.Eventually.of_forall fun u => by positivity),
        integral_const_mul, integral_gaussian]
    _ = _ := by
      congr 1
      simp only [A, I]
      ring

end

end LVUnique
