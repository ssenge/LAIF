import Mathlib

/-!
# Gate and query accounting

The pieces of the glue circuits are counted from the cost of the primitive operations on `ℓ`-bit
numbers (sums, products, equality and zero tests), the deferred-measurement factor of one run of the
semidirect-product solver, and the reflection about `|0⟩`. All bounds are worst case.
-/

namespace UnitriHSP

/-- Primitive costs (gates) of operations on `ℓ`-bit numbers: each of the first three is at most
`cmul ℓ²`, a zero test at most `cmul ℓ`. -/
structure Prim (cmul ℓ : ℝ) where
  mulc : ℝ
  addc : ℝ
  zc : ℝ
  mulc_le : mulc ≤ cmul * ℓ ^ 2
  addc_le : addc ≤ cmul * ℓ ^ 2
  zc_le : zc ≤ cmul * ℓ
  mulc_nn : 0 ≤ mulc
  addc_nn : 0 ≤ addc
  zc_nn : 0 ≤ zc

namespace Prim
variable {cmul ℓ : ℝ} (π : Prim cmul ℓ)

/-- Evaluating `Φ_r`: five products and two sums. -/
def phi : ℝ := 5 * π.mulc + 2 * π.addc
/-- Membership in the known part: six products, three differences, six zero tests. -/
def mem : ℝ := 6 * π.mulc + 3 * π.addc + 6 * π.zc
/-- Comparing two oracle values of `m` bits and bookkeeping. -/
def cmp (m : ℝ) : ℝ := 2 * m + 2
/-- Processing one list element. -/
def elem (m : ℝ) : ℝ := π.phi + π.mem + cmp m
/-- Controlled twisted oracle: compute, query, uncompute. -/
def orc : ℝ := 2 * π.phi
/-- One coherent run of the semidirect-product solver with list processing. -/
def run (cdm u m : ℝ) : ℝ := cdm * u + u * π.orc + u * π.elem m
/-- The search circuit `A`: three runs, the uniform superposition, the range test, the flag. -/
def Ag (cdm u m : ℝ) : ℝ := 3 * π.run cdm u m + ℓ + cmul * ℓ ^ 2 + (3 * u + 1)
/-- Number of qubits of `A`. -/
def nA (cdm u m : ℝ) : ℝ := π.Ag cdm u m + 9 * u * (6 * ℓ + m)
/-- Gates for one application of `A` or `A⁻¹` with the reflections. -/
def appl (cdm cS u m : ℝ) : ℝ := π.Ag cdm u m + cS * (π.nA cdm u m + 1)
/-- Gates of one plain solve (three runs and the list processing). -/
def solve1 (u m : ℝ) : ℝ := 3 * (u + u * π.elem m)

/-- `v`. -/
def vconst (cdm cmul ℓ m : ℝ) : ℝ := cdm + 36 * cmul * ℓ ^ 2 + 2 * m + 3

variable {cdm cS u m : ℝ}

theorem elem_le (hc : 1 ≤ cmul) (hl : 1 ≤ ℓ) : π.elem m ≤ 22 * cmul * ℓ ^ 2 + 2 * m + 2 := by
  have h1 := π.mulc_le
  have h2 := π.addc_le
  have h3 : π.zc ≤ cmul * ℓ ^ 2 := π.zc_le.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  unfold elem phi mem cmp
  nlinarith

theorem orc_le (hc : 1 ≤ cmul) : π.orc ≤ 14 * cmul * ℓ ^ 2 := by
  have h1 := π.mulc_le
  have h2 := π.addc_le
  unfold orc phi
  nlinarith

theorem run_le (hc : 1 ≤ cmul) (hl : 1 ≤ ℓ) (hu : 0 ≤ u) :
    π.run cdm u m ≤ u * (vconst cdm cmul ℓ m - 1) := by
  have h1 := π.elem_le hc hl (m := m)
  have h2 := π.orc_le hc
  unfold run vconst
  nlinarith [mul_le_mul_of_nonneg_left h1 hu, mul_le_mul_of_nonneg_left h2 hu]

theorem Ag_le (hc : 1 ≤ cmul) (hl : 1 ≤ ℓ) (hu : 1 ≤ u) (hm : 0 ≤ m) (hd : 1 ≤ cdm) :
    π.Ag cdm u m ≤ 4 * u * vconst cdm cmul ℓ m := by
  have h1 := π.run_le hc hl (cdm := cdm) (u := u) (m := m) (by linarith)
  have hv : 36 * cmul * ℓ ^ 2 + 3 ≤ vconst cdm cmul ℓ m := by unfold vconst; linarith
  have hcl : cmul * ℓ ^ 2 ≥ ℓ := by nlinarith
  have hcl1 : cmul * ℓ ^ 2 ≥ 1 := by nlinarith
  have huv : u * vconst cdm cmul ℓ m ≥ cmul * ℓ ^ 2 + ℓ + 1 := by nlinarith
  unfold Ag
  nlinarith

theorem nA_le (hc : 1 ≤ cmul) (hl : 1 ≤ ℓ) (hu : 1 ≤ u) (hm : 0 ≤ m) (hd : 1 ≤ cdm) :
    π.nA cdm u m ≤ 13 * u * vconst cdm cmul ℓ m := by
  have h1 := π.Ag_le hc hl hu hm hd (cdm := cdm)
  have hv : 6 * ℓ + m ≤ vconst cdm cmul ℓ m := by unfold vconst; nlinarith
  unfold nA
  nlinarith [mul_le_mul_of_nonneg_left hv (by linarith : (0 : ℝ) ≤ 9 * u)]

theorem appl_le (hc : 1 ≤ cmul) (hl : 1 ≤ ℓ) (hu : 1 ≤ u) (hm : 0 ≤ m) (hd : 1 ≤ cdm) (hS : 1 ≤ cS) :
    π.appl cdm cS u m ≤ (4 + 14 * cS) * u * vconst cdm cmul ℓ m := by
  have h1 := π.Ag_le hc hl hu hm hd (cdm := cdm)
  have h2 := π.nA_le hc hl hu hm hd (cdm := cdm)
  have hv : 1 ≤ vconst cdm cmul ℓ m := by unfold vconst; nlinarith
  have huv : 1 ≤ u * vconst cdm cmul ℓ m := by nlinarith
  unfold appl
  nlinarith [mul_le_mul_of_nonneg_left (show π.nA cdm u m + 1 ≤ 14 * u * vconst cdm cmul ℓ m by nlinarith)
    (by linarith : (0 : ℝ) ≤ cS)]

theorem solve1_le (hc : 1 ≤ cmul) (hl : 1 ≤ ℓ) (hu : 0 ≤ u) (hm : 0 ≤ m) (hd : 1 ≤ cdm) :
    π.solve1 u m ≤ 3 * u * vconst cdm cmul ℓ m := by
  have h1 := π.elem_le hc hl (m := m)
  unfold solve1 vconst
  nlinarith [mul_le_mul_of_nonneg_left h1 hu, mul_nonneg hu (show 0 ≤ cdm + 14 * cmul * ℓ ^ 2 by nlinarith)]

end Prim
/-- Polynomial form: queries and gates are `O(√p · λ^κ)` with `λ = log₂ p`. -/
theorem poly_bound (cm km cR kR cB kB C cmul cdm cS : ℝ) (hcm : 0 ≤ cm) (hkm : 0 ≤ km) (hcR : 0 ≤ cR)
    (hkR : 0 ≤ kR) (hcB : 0 ≤ cB) (hkB : 0 ≤ kB) (hC : 1 ≤ C) (hc : 1 ≤ cmul) (hd : 1 ≤ cdm)
    (hS : 1 ≤ cS) :
    ∃ c κ : ℝ, 0 ≤ c ∧ ∀ (L s ℓ m u TR cap : ℝ), 1 ≤ L → 1 ≤ s → 1 ≤ ℓ → ℓ ≤ 2 * L → 0 ≤ m →
      m ≤ cm * L ^ km → 0 ≤ u → u ≤ cB * L ^ kB → 0 ≤ TR → TR ≤ cR * L ^ kR → 0 ≤ cap →
      cap ≤ 15 * C * s →
      TR + 9 * u * (cap + 3) ≤ c * s * L ^ κ ∧
      TR + 3 * u + 1 + 9 * u * Prim.vconst cdm cmul ℓ m + (4 + 14 * cS) * u * Prim.vconst cdm cmul ℓ m * cap
        ≤ c * s * L ^ κ := by
  set e := max 2 km with he
  set V := cdm + 144 * cmul + 2 * cm + 3 with hV
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  refine ⟨cR + 3 * cB + 1 + 9 * cB * V + 15 * (4 + 14 * cS) * C * cB * V + 135 * cB * C + 27 * cB,
    kR + kB + e, ?_, ?_⟩
  · positivity
  intro L s ℓ m u TR cap hL hs hl hl2 hm0 hm hu hu2 hTR hTR2 hcap0 hcap
  have he0 : 0 ≤ e := le_trans (by norm_num) (le_max_left _ _)
  have hLpos : 0 < L := by linarith
  have hκ : 1 ≤ L ^ (kR + kB + e) := Real.one_le_rpow hL (by linarith [he0])
  have hA : L ^ kR ≤ L ^ (kR + kB + e) := Real.rpow_le_rpow_of_exponent_le hL (by linarith [he0])
  have hB : L ^ kB ≤ L ^ (kR + kB + e) := Real.rpow_le_rpow_of_exponent_le hL (by linarith [he0])
  have hE : L ^ e ≤ L ^ (kR + kB + e) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hBE : L ^ (kB + e) ≤ L ^ (kR + kB + e) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hE1 : 1 ≤ L ^ e := Real.one_le_rpow hL he0
  have hL2 : L ^ 2 ≤ L ^ e := by
    have : L ^ (2 : ℝ) ≤ L ^ e := Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
    simpa using this
  have hmE : m ≤ cm * L ^ e := hm.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)) hcm)
  have hv : Prim.vconst cdm cmul ℓ m ≤ V * L ^ e := by
    unfold Prim.vconst
    have h1 : ℓ ^ 2 ≤ 4 * L ^ 2 := by nlinarith
    have h2 : cmul * ℓ ^ 2 ≤ cmul * (4 * L ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
    rw [hV]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (by linarith : (0 : ℝ) ≤ cmul), mul_le_mul_of_nonneg_left hE1 (by linarith : (0 : ℝ) ≤ cdm),
      mul_le_mul_of_nonneg_left hE1 (by linarith : (0 : ℝ) ≤ cm)]
  have hv0 : 0 ≤ Prim.vconst cdm cmul ℓ m := by unfold Prim.vconst; nlinarith
  have huv : u * Prim.vconst cdm cmul ℓ m ≤ cB * V * L ^ (kB + e) := by
    calc u * Prim.vconst cdm cmul ℓ m ≤ (cB * L ^ kB) * (V * L ^ e) :=
          mul_le_mul hu2 hv hv0 (by positivity)
      _ = cB * V * L ^ (kB + e) := by rw [Real.rpow_add hLpos]; ring
  set M := L ^ (kR + kB + e) with hM
  have hs0 : 0 ≤ s := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hMT : M ≤ s * M := by nlinarith
  have hTRb : TR ≤ cR * M := hTR2.trans (mul_le_mul_of_nonneg_left hA hcR)
  have hub : u ≤ cB * M := hu2.trans (mul_le_mul_of_nonneg_left hB hcB)
  have huvb : u * Prim.vconst cdm cmul ℓ m ≤ cB * V * M :=
    huv.trans (mul_le_mul_of_nonneg_left hBE (by positivity))
  have h1 : u * cap ≤ cB * M * (15 * C * s) :=
    mul_le_mul hub hcap hcap0 (by positivity)
  have h2 : (u * Prim.vconst cdm cmul ℓ m) * cap ≤ (cB * V * M) * (15 * C * s) :=
    mul_le_mul huvb hcap hcap0 (by positivity)
  have hCnn : 0 ≤ C := by linarith
  have hT0 : 0 ≤ s * M := mul_nonneg hs0 hM0
  have c1 : 0 ≤ cR + 3 * cB + 1 + 9 * cB * V + 15 * (4 + 14 * cS) * C * cB * V + 135 * cB * C + 27 * cB := by
    positivity
  obtain ⟨T, hT⟩ : ∃ T, T = s * M := ⟨_, rfl⟩
  have hMT' : M ≤ T := hT ▸ hMT
  have hT0' : 0 ≤ T := hT ▸ hT0
  have f1 : cB * M * (15 * C * s) = 15 * C * cB * T := by rw [hT]; ring
  have f2 : (cB * V * M) * (15 * C * s) = 15 * C * cB * V * T := by rw [hT]; ring
  have g1 : cR * M ≤ cR * T := mul_le_mul_of_nonneg_left hMT' hcR
  have g2 : cB * M ≤ cB * T := mul_le_mul_of_nonneg_left hMT' hcB
  have g3 : cB * V * M ≤ cB * V * T := mul_le_mul_of_nonneg_left hMT' (by positivity)
  have g4 : M ≤ T := hMT'
  have hc' : (cR + 3 * cB + 1 + 9 * cB * V + 15 * (4 + 14 * cS) * C * cB * V + 135 * cB * C + 27 * cB) * s * M =
      (cR + 3 * cB + 1 + 9 * cB * V + 15 * (4 + 14 * cS) * C * cB * V + 135 * cB * C + 27 * cB) * T := by
    rw [hT]; ring
  rw [hc']
  have n1 : 0 ≤ cB := hcB
  have n2 : 0 ≤ cR := hcR
  have n3 : 0 ≤ cS := by linarith
  have k1 : 0 ≤ cB * T := mul_nonneg n1 hT0'
  have k2 : 0 ≤ C * cB * T := mul_nonneg (mul_nonneg hCnn n1) hT0'
  have k3 : 0 ≤ cB * V * T := mul_nonneg (mul_nonneg n1 hV0) hT0'
  have k4 : 0 ≤ C * cB * V * T := mul_nonneg (mul_nonneg (mul_nonneg hCnn n1) hV0) hT0'
  have k5 : 0 ≤ cS * C * cB * V * T := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg n3 hCnn) n1) hV0) hT0'
  constructor
  · have e9 : 9 * u * (cap + 3) = 9 * (u * cap) + 27 * u := by ring
    rw [e9]
    have : TR + (9 * (u * cap) + 27 * u) ≤ cR * T + 9 * (15 * C * cB * T) + 27 * (cB * T) := by
      rw [f1] at h1
      linarith
    refine this.trans ?_
    linarith [mul_nonneg n2 hT0', k1, k2, k3, k4, k5, hT0']
  · have : TR + 3 * u + 1 + 9 * u * Prim.vconst cdm cmul ℓ m +
        (4 + 14 * cS) * u * Prim.vconst cdm cmul ℓ m * cap ≤
        cR * T + 3 * (cB * T) + T + 9 * (cB * V * T) + (4 + 14 * cS) * (15 * C * cB * V * T) := by
      have h3 : (4 + 14 * cS) * u * Prim.vconst cdm cmul ℓ m * cap =
          (4 + 14 * cS) * ((u * Prim.vconst cdm cmul ℓ m) * cap) := by ring
      have h4 : 9 * u * Prim.vconst cdm cmul ℓ m = 9 * (u * Prim.vconst cdm cmul ℓ m) := by ring
      rw [h3, h4]
      have h5 := mul_le_mul_of_nonneg_left (f2 ▸ h2) (by linarith : (0 : ℝ) ≤ 4 + 14 * cS)
      have hT1 : 1 ≤ T := le_trans hκ g4
      linarith [mul_le_mul_of_nonneg_left (huvb.trans g3) (by norm_num : (0 : ℝ) ≤ 9)]
    refine this.trans ?_
    linarith [mul_nonneg n2 hT0', k1, k2, k3, k4, k5, hT0']

end UnitriHSP
