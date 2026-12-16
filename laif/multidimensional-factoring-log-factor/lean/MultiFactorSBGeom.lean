import Mathlib
import MultiFactorSBNum
namespace MultiFactor

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- `H₀ = d ⌈e^{31 (d+r)}⌉` of the proof of [1, Thm 3.18]. -/
noncomputable def H0f (d r : ℕ) : ℕ := d * ⌈Real.exp (31 * ((d + r : ℕ) : ℝ))⌉₊

/-- The integer `⌈d (d+r) (5/2)^{d+r}⌉` with `H₁ = k H₀`. -/
noncomputable def kf (d r : ℕ) : ℕ := ⌈(d : ℝ) * ((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r)⌉₊

/-- `H₁ = ⌈d (d+r) (5/2)^{d+r}⌉ H₀`. -/
noncomputable def H1f (d r : ℕ) : ℕ := kf d r * H0f d r

lemma hasShortBasis_mono {n : ℕ} {L : (Fin n → ℤ) → Prop} {B B' : ℝ}
    (h : HasShortBasis n L B) (hle : B ≤ B') : HasShortBasis n L B' := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1, fun i => (h2 i).trans hle, h3⟩

lemma smul_mem_relLat {N n : ℕ} (c : Fin n → (ZMod N)ˣ) (M : ℕ) (v : Fin n → ℤ)
    (hv : v ∈ relLat fun i => c i ^ M) : (M : ℤ) • v ∈ relLat c := by
  rw [mem_relLat] at hv ⊢
  rw [← hv]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [zpow_mul, zpow_natCast]

lemma H0f_ge (d r : ℕ) : (d : ℝ) * Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ H0f d r := by
  unfold H0f; push_cast
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)

lemma kf_ge (d r : ℕ) : (d : ℝ) * ((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r) ≤ kf d r :=
  Nat.le_ceil _

/-- The deterministic core of the proof of [1, Thm 3.18]: if the character sums are small at
`H₀` and `H₁` then `L` has a short basis. -/
lemma basis_of_good (h37 : Lemma37) (C : ℝ) (hC0 : 0 ≤ C) (h38 : Lemma38At C)
    (h316 : Lemma316) (h317 : Lemma317)
    (N d r M : ℕ) [NeZero N] (b : Fin d → ℕ) (x : Fin r → (ZMod N)ˣ)
    (hb : ∀ i, IsUnit ((b i : ℕ) : ZMod N)) (hd : 4 ≤ d) (hdC : 4 * C ≤ d)
    (hnum : 4 * ((d + r : ℕ) : ℝ) ^ 5 * (5 / 2 : ℝ) ^ (d + r) ≤ Real.exp ((d + r : ℕ) : ℝ))
    (hM1 : 1 ≤ M) (hM : (M : ℝ) ≤ Real.exp (10 * (d : ℝ)))
    (hZ0 : Zsum N d (H0f d r) b ≤ (d : ℝ) ^ (-(d : ℝ)) * (2 * (H0f d r : ℝ) + 1) ^ d)
    (hZ1 : Zsum N d (H1f d r) b ≤ (d : ℝ) ^ (-(d : ℝ)) * (2 * (H1f d r : ℝ) + 1) ^ d) :
    HasShortBasis (d + r) (InRel N d r b x) (Real.exp (42 * ((d : ℝ) + r))) := by
  have hd1 : 1 ≤ d := by omega
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : 1 ≤ d + r := by omega
  have hnpos : (0 : ℝ) < ((d + r : ℕ) : ℝ) := by exact_mod_cast hn1
  have hY : 0 < ((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r) := by positivity
  -- sizes
  have hk4 : 4 * (((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r)) ≤ kf d r := by
    refine le_trans ?_ (kf_ge d r)
    nlinarith
  have hk1 : 1 ≤ kf d r := by
    have : (1 : ℝ) ≤ kf d r := by
      have h5 : (1 : ℝ) ≤ (5 / 2 : ℝ) ^ (d + r) := one_le_pow₀ (by norm_num)
      have : (1 : ℝ) ≤ ((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn1) h5
      linarith
    exact_mod_cast this
  have hE1 : (1 : ℝ) ≤ Real.exp (31 * ((d + r : ℕ) : ℝ)) := Real.one_le_exp (by positivity)
  have hH0ge4 : 4 ≤ H0f d r := by
    unfold H0f
    have : 1 ≤ ⌈Real.exp (31 * ((d + r : ℕ) : ℝ))⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (by linarith)).ne'
    nlinarith
  have hH0pos : (0 : ℝ) < H0f d r := by exact_mod_cast (by omega : 0 < H0f d r)
  have hH1eq : H1f d r = kf d r * H0f d r := rfl
  have hlt : H0f d r < H1f d r := by
    rw [hH1eq]
    have : 4 ≤ kf d r := by
      have hY1 : (1 : ℝ) ≤ ((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn1) (one_le_pow₀ (by norm_num))
      have : (4 : ℝ) ≤ kf d r := by linarith
      exact_mod_cast this
    nlinarith
  have hdvd : H0f d r ∣ H1f d r := Dvd.intro_left _ hH1eq.symm
  have hH1ge : (d : ℝ) * Real.exp (31 * ((d + r : ℕ) : ℝ)) ≤ H1f d r := by
    refine (H0f_ge d r).trans ?_
    exact_mod_cast hlt.le
  -- count estimates
  have hc0 := count_close h37 C hC0 h38 N d r M (H0f d r) b x hb hd1 hM1 (H0f_ge d r) hZ0
  have hc1 := count_close h37 C hC0 h38 N d r M (H1f d r) b x hb hd1 hM1 hH1ge hZ1
  set m : ℕ := subOrd fun i => (cU b x i) ^ M with hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast subOrd_pos _
  have hidx : (relLat fun i => (cU b x i) ^ M).index = m := index_relLat _
  have hε : 2 * C / d ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hd0 (by norm_num)]; linarith
  have hε0 : 0 ≤ 2 * C / d := by positivity
  -- theta
  have theta : ∀ H : ℕ, 0 < H →
      |(cubeCount (relLat fun i => (cU b x i) ^ M) H : ℝ) - (2 * (H : ℝ) + 1) ^ (d + r) / m| ≤
        (2 * C / d) * ((2 * (H : ℝ) + 1) ^ (d + r) / m) →
      (1 / 2 : ℝ) ≤ (cubeCount (relLat fun i => (cU b x i) ^ M) H : ℝ) * m / (2 * (H : ℝ) + 1) ^ (d + r) ∧
      (cubeCount (relLat fun i => (cU b x i) ^ M) H : ℝ) * m / (2 * (H : ℝ) + 1) ^ (d + r) ≤ 3 / 2 := by
    intro H hH hcl
    have hP : (0 : ℝ) < (2 * (H : ℝ) + 1) ^ (d + r) := by positivity
    have hX : (0 : ℝ) < (2 * (H : ℝ) + 1) ^ (d + r) / m := by positivity
    have e : (cubeCount (relLat fun i => (cU b x i) ^ M) H : ℝ) * m / (2 * (H : ℝ) + 1) ^ (d + r) =
        (cubeCount (relLat fun i => (cU b x i) ^ M) H : ℝ) / ((2 * (H : ℝ) + 1) ^ (d + r) / m) := by
      field_simp
    rw [e]
    obtain ⟨h1, h2⟩ := abs_le.mp hcl
    constructor
    · rw [le_div_iff₀ hX]; nlinarith
    · rw [div_le_iff₀ hX]; nlinarith
  obtain ⟨t0a, t0b⟩ := theta _ (by omega) hc0
  obtain ⟨t1a, t1b⟩ := theta _ (by omega) hc1
  set θ₀ : ℝ := (cubeCount (relLat fun i => (cU b x i) ^ M) (H0f d r) : ℝ) * m /
    (2 * (H0f d r : ℝ) + 1) ^ (d + r) with hθ₀
  set θ₁ : ℝ := (cubeCount (relLat fun i => (cU b x i) ^ M) (H1f d r) : ℝ) * m /
    (2 * (H1f d r : ℝ) + 1) ^ (d + r) with hθ₁
  have hP0 : (0 : ℝ) < (2 * (H0f d r : ℝ) + 1) ^ (d + r) := by positivity
  have hP1 : (0 : ℝ) < (2 * (H1f d r : ℝ) + 1) ^ (d + r) := by positivity
  have hidx' : ((relLat fun i => (cU b x i) ^ M).index : ℝ) = m := by rw [hidx]
  have hv := h316 (d + r) hn1 (relLat fun i => (cU b x i) ^ M) (by rw [hidx]; exact (subOrd_pos _).ne')
    (H0f d r) (H1f d r) (by omega) hlt hdvd θ₀ θ₁ (by linarith) (by linarith)
    (by rw [hidx']; rw [hθ₀]; field_simp)
    (by rw [hidx']; rw [hθ₁]; field_simp)
    (by
      have hq : θ₀ / θ₁ ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hHH : (H1f d r : ℝ) / H0f d r = kf d r := by
        rw [hH1eq]; push_cast; field_simp
      rw [hHH]
      calc θ₀ / θ₁ * (((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r)) ≤ 3 * (((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r)) := by
            gcongr
        _ < 4 * (((d + r : ℕ) : ℝ) * (5 / 2 : ℝ) ^ (d + r)) := by linarith
        _ ≤ kf d r := hk4)
  obtain ⟨v, hv1, hv2, hv3⟩ := hv
  have hb' := h317 (d + r) hn1 (relLat fun i => (cU b x i) ^ M) (relLat (cU b x))
    (by rw [hidx]; exact (subOrd_pos _).ne') (by rw [index_relLat]; exact (subOrd_pos _).ne')
    M hM1 (fun w hw => smul_mem_relLat _ M w hw) (H1f d r : ℝ) (by exact_mod_cast (by omega : 0 < H1f d r))
    v hv1 (fun k j => by exact_mod_cast hv2 k j) hv3
  have hpred : (fun w : Fin (d + r) → ℤ => w ∈ relLat (cU b x)) = InRel N d r b x :=
    funext fun w => propext (inRel_iff_relLat b x w).symm
  rw [hpred] at hb'
  refine hasShortBasis_mono hb' ?_
  have := norm_bound_arith d r M hd1 hM hnum
  simpa [H1f, kf, H0f] using this

end MultiFactor
