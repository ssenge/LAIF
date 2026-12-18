import Mathlib
import U11H2_Lattice
import U11H3_Lat
import MlweJ

/-!
# Three forms of lattice smoothness

For a lattice `L` with basis `b` in a Euclidean space:

* `U11H2.SmoothAt ε s L`: for every sublattice `W` of the dual, `ρ_{1/s}(W) ≤ (1+ε)^{rk W}`;
* `U11H3.Smooth ε' b s`: `ρ_{1/s}(L* \ {0}) ≤ ε'`;
* `MlweJ.eta L ε'`: the infimum of the widths `s` with `ρ_{1/s}(L* \ {0}) ≤ ε'`.

Here `ρ_{1/s}(y) = exp(-π s² ‖y‖²)`.  The adapters take the full dual as the sublattice, and a
smooth width as a member of the set whose infimum is `η`.
-/

open scoped ENNReal
open Real

namespace U11AD

variable {ι : Type} [Fintype ι] {r : ℕ}

/-- The lattice spanned over `ℤ` by `b`. -/
noncomputable abbrev latOf (b : Fin r → U11H3.EuI ι) : Submodule ℤ (U11H3.EuI ι) :=
  Submodule.span ℤ (Set.range b)

theorem span_latOf (b : Fin r → U11H3.EuI ι) :
    Submodule.span ℝ ((latOf b : Submodule ℤ _) : Set (U11H3.EuI ι)) = Submodule.span ℝ (Set.range b) :=
  Submodule.span_span_of_tower ℤ ℝ _

theorem dualIn_eq_dualSet (b : Fin r → U11H3.EuI ι) :
    U11H2.dualIn (latOf b) = U11H3.dualSet b := by
  ext y
  unfold U11H2.dualIn U11H3.dualSet
  rw [span_latOf]
  simp only [Set.mem_setOf_eq]
  refine and_congr_right fun _ => ⟨fun h i => h _ (Submodule.subset_span ⟨i, rfl⟩), fun h x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | zero => exact ⟨0, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨c, hc⟩ := hz
    exact ⟨a + c, by rw [inner_add_right, ha, hc]; push_cast; ring⟩
  | smul k x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨k • a, by rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, ha]; simp⟩

/-- The mass of the whole dual set is one plus the mass of the nonzero part. -/
theorem rho_dual_eq (b : Fin r → U11H3.EuI ι) (s : ℝ) :
    U11H2.rho (1 / s) (U11H3.dualSet b) = 1 + U11H3.dualMass b s := by
  unfold U11H2.rho U11H3.dualMass
  have hf : ∀ y : U11H3.EuI ι,
      ENNReal.ofReal (Real.exp (-π * ‖y‖ ^ 2 / (1 / s) ^ 2)) =
        ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖y‖ ^ 2)) := by
    intro y
    congr 2
    rw [one_div, inv_pow, div_inv_eq_mul]; ring
  simp_rw [hf]
  set g : U11H3.EuI ι → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-π * s ^ 2 * ‖y‖ ^ 2)) with hg
  rw [tsum_subtype (U11H3.dualSet b) g]
  have h2 : ∑' w : {w // w ∈ U11H3.dualSet b ∧ w ≠ 0}, g w =
      ∑' y, ({w | w ∈ U11H3.dualSet b ∧ w ≠ 0} : Set (U11H3.EuI ι)).indicator g y :=
    tsum_subtype {w | w ∈ U11H3.dualSet b ∧ w ≠ 0} g
  rw [h2]
  rw [tsum_eq_add_tsum_ite (0 : U11H3.EuI ι)]
  have h0 : (U11H3.dualSet b).indicator g 0 = 1 := by
    have : (0 : U11H3.EuI ι) ∈ U11H3.dualSet b :=
      ⟨Submodule.zero_mem _, fun i => ⟨0, by simp⟩⟩
    simp [Set.indicator_of_mem this, hg]
  rw [h0]
  congr 1
  refine tsum_congr fun y => ?_
  by_cases hy : y = 0
  · simp [hy]
  · by_cases hm : y ∈ U11H3.dualSet b <;> simp [Set.indicator, hy, hm]

/-- `[D2]` Smoothness at `s` for all sublattices of the dual gives smoothness of the whole dual
mass at level `(1+ε)^{rk L} - 1`. -/
theorem smoothAt_to_smooth (b : Fin r → U11H3.EuI ι) {ε s : ℝ} (hε : 0 ≤ ε)
    (h : U11H2.SmoothAt ε s (latOf b)) :
    U11H3.Smooth ((1 + ε) ^ U11H2.rk (latOf b) - 1) b s := by
  set L := latOf b with hL
  let W : Submodule ℤ (U11H3.EuI ι) :=
    { carrier := U11H2.dualIn L
      add_mem' := by
        rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        refine ⟨add_mem hx1 hy1, fun z hz => ?_⟩
        obtain ⟨a, ha⟩ := hx2 z hz; obtain ⟨c, hc⟩ := hy2 z hz
        exact ⟨a + c, by rw [inner_add_left, ha, hc]; push_cast; ring⟩
      zero_mem' := ⟨zero_mem _, fun z _ => ⟨0, by simp⟩⟩
      smul_mem' := by
        rintro k x ⟨hx1, hx2⟩
        refine ⟨Submodule.smul_of_tower_mem _ k hx1, fun z hz => ?_⟩
        obtain ⟨a, ha⟩ := hx2 z hz
        exact ⟨k * a, by
          rw [← Int.cast_smul_eq_zsmul ℝ k x, inner_smul_left]
          simp [ha]⟩ }
  have hW : (W : Set (U11H3.EuI ι)) = U11H2.dualIn L := rfl
  have h1 := h W (by rw [hW])
  rw [hW, dualIn_eq_dualSet, rho_dual_eq] at h1
  have hrk : U11H2.rk W ≤ U11H2.rk L := by
    unfold U11H2.rk
    apply Submodule.finrank_mono
    refine Submodule.span_le.2 fun y hy => ?_
    rw [hW] at hy
    exact hy.1
  have h1' : 1 + U11H3.dualMass b s ≤ ENNReal.ofReal ((1 + ε) ^ U11H2.rk L) :=
    h1.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ (by linarith) hrk))
  unfold U11H3.Smooth
  have hX : (1 : ℝ) ≤ (1 + ε) ^ U11H2.rk L := one_le_pow₀ (by linarith)
  have : ENNReal.ofReal ((1 + ε) ^ U11H2.rk L) = 1 + ENNReal.ofReal ((1 + ε) ^ U11H2.rk L - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
    congr 1; ring
  rw [this] at h1'
  exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h1'

/-- For a basis spanning the ambient space, the dual set of the lattice (all vectors with integral
pairing) is the dual set of the basis. -/
theorem mlweJ_dualSet_eq {n : ℕ} (b : Fin r → U11H3.EuI (Fin n))
    (hb : Submodule.span ℝ (Set.range b) = ⊤) :
    MlweJ.dualSet (MlweJ.lat b) = U11H3.dualSet b := by
  ext y
  constructor
  · intro hy
    exact ⟨by rw [hb]; trivial, fun i => hy _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  · intro hy
    have h2 : y ∈ U11H2.dualIn (latOf b) := by rw [dualIn_eq_dualSet]; exact hy
    exact h2.2

/-- The nonzero dual mass of the lattice equals the dual mass of the basis, for a spanning basis. -/
theorem dualG_eq_dualMass {n : ℕ} (b : Fin r → U11H3.EuI (Fin n))
    (hb : Submodule.span ℝ (Set.range b) = ⊤) (s : ℝ) :
    MlweJ.dualG (MlweJ.lat b) s = U11H3.dualMass b s := by
  unfold MlweJ.dualG U11H3.dualMass
  rw [mlweJ_dualSet_eq b hb]

/-- `[D2]` A smooth width bounds the smoothing parameter: if `ρ_{1/s}(L* \ {0}) ≤ ε'` for a lattice
whose basis spans the space, then `η_{ε'}(L) ≤ s`.  (The width `s` is the member of the defining
set; the width `1/s` would be the wrong scale, since `ρ_{1/s}(y) = exp(-π s² ‖y‖²)` is increasing in `s`.) -/
theorem smooth_eta {n : ℕ} (b : Fin r → U11H3.EuI (Fin n))
    (hb : Submodule.span ℝ (Set.range b) = ⊤) {ε' s : ℝ} (hs : 0 < s)
    (h : U11H3.Smooth ε' b s) : MlweJ.eta (MlweJ.lat b) ε' ≤ ENNReal.ofReal s := by
  unfold MlweJ.eta
  apply sInf_le
  refine ⟨s, hs, rfl, ?_⟩
  rw [dualG_eq_dualMass b hb]
  exact h

end U11AD
