import Mathlib
import U12Q2_Defs
import U12Q2_Basic
import U12Q2_Lat
import U12Q2_Num
import U12Q2_Run

/-!
# DilateReduce for module lattices: removal of long Gram-Schmidt vectors keeps `A L(s)`
-/

open Finset InnerProductSpace Submodule

namespace U12Q2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma isBasis_mono {B : ℕ → E} {m k : ℕ} (h : IsBasis B m) (hk : k ≤ m) : IsBasis B k :=
  LinearIndepOn.mono h (fun x hx => Set.mem_Iio.2 (lt_of_lt_of_le (Set.mem_Iio.1 hx) hk))

lemma sP_pos {P : Par E} {Th : LatThy E} (H : Hyps P Th) : 0 < sP P := mul_pos H.etapos H.dpos

lemma hasBasis_L {P : Par E} {Th : LatThy E} (H : Hyps P Th) : HasBasis (lat P.B0 P.r0) := ⟨_, _, H.b0, rfl⟩

lemma Ls_props {P : Par E} {Th : LatThy E} (H : Hyps P Th) :
    HasBasis (Ls P Th) ∧ Th.Smooth (sP P) (Ls P Th) ∧ Prim (Ls P Th) (lat P.B0 P.r0) :=
  let h := H.p33 _ (hasBasis_L H) _ (sP_pos H)
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- A smooth sublattice of the input is moved by `A` into the `2s`-smooth part of every lattice that contains
its image. -/
lemma lam0_le {P : Par E} {Th : LatThy E} (H : Hyps P Th) {A : E ≃ₗ[ℝ] E} {J : ℕ} (hJ : J ≤ 3 * P.n ^ 2)
    (hb : ∀ y ∈ span ℝ (Ls P Th : Set E), ‖A y‖ ^ 2 ≤ (1 + 0.07 / (P.n : ℝ) ^ 2) ^ J * ‖y‖ ^ 2)
    {X : Submodule ℤ E} (hX : HasBasis X) (hle : img A.toLinearMap (Ls P Th) ≤ X) :
    img A.toLinearMap (Ls P Th) ≤ Th.sm (2 * sP P) X := by
  have hn1 : 1 ≤ P.n := by have := H.n2; omega
  have hnorm : ∀ y ∈ span ℝ (Ls P Th : Set E), ‖A.toLinearMap y‖ ≤ 1.2 * ‖y‖ := fun y hy =>
    norm_le_of_growth hn1 hJ (norm_nonneg _) (hb y hy) (norm_nonneg _)
  have hsm := (Ls_props H).2.1
  have h1 : Th.Smooth (1.2 * sP P) (img A.toLinearMap (Ls P Th)) :=
    H.li (Ls P Th) _ A.toLinearMap (sP P) 1.2 (sP_pos H) (by norm_num) hsm hnorm le_rfl
      (fun x hx => subset_span hx)
  have h2 := (H.p33 X hX (1.2 * sP P) (by have := sP_pos H; positivity)).2.2.2.1 _ hle h1
  have h3 := (H.p33 X hX (1.2 * sP P) (by have := sP_pos H; positivity)).2.2.2.2.1 (2 * sP P)
    (by have := sP_pos H; linarith)
  exact h2.trans h3

/-- Removing a basis vector with a long Gram-Schmidt vector keeps `A L(s)`. -/
lemma peel {P : Par E} {Th : LatThy E} (H : Hyps P Th) {A : E ≃ₗ[ℝ] E} {J : ℕ} (hJ : J ≤ 3 * P.n ^ 2)
    (hb : ∀ y ∈ span ℝ (Ls P Th : Set E), ‖A y‖ ^ 2 ≤ (1 + 0.07 / (P.n : ℝ) ^ 2) ^ J * ‖y‖ ^ 2)
    {Bl : ℕ → E} {m k : ℕ} (hB : IsBasis Bl m) (hk : k ≤ m)
    (hg : ∀ i, k ≤ i → i < m → 2 * P.d < gsn Bl i)
    (hle : img A.toLinearMap (Ls P Th) ≤ lat Bl m) : img A.toLinearMap (Ls P Th) ≤ lat Bl k := by
  induction' hm : m - k with j ih generalizing m
  · have : m = k := by omega
    subst this; exact hle
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hB' : IsBasis Bl m' := isBasis_mono hB (by omega)
    have hsm := lam0_le H hJ hb ⟨Bl, m' + 1, hB, rfl⟩ hle
    have hw : ‖dualVec Bl m'‖ < P.η / (2 * sP P) := by
      rw [dualVec_norm hB]
      have hgt := hg m' (by omega) (by omega)
      have hd := H.dpos
      have he := H.etapos
      unfold sP
      have : P.η / (2 * (P.η * P.d)) = 1 / (2 * P.d) := by field_simp
      rw [this]
      have hpos : 0 < 2 * P.d := by positivity
      exact one_div_lt_one_div_of_lt hpos hgt
    have horth : ∀ x ∈ img A.toLinearMap (Ls P Th), inner ℝ (dualVec Bl m') x = (0 : ℝ) := fun x hx =>
      H.p33c _ ⟨Bl, m' + 1, hB, rfl⟩ (2 * sP P) (by have := sP_pos H; positivity) _ (dualVec_isDual hB) hw x
        (hsm hx)
    have h1 := le_lat_of_orth hB hle horth
    exact ih hB' (by omega) (fun i hi1 hi2 => hg i hi1 (by omega)) h1 (by omega)

lemma modSpan_T (P : Par E) (B : ℕ → E) (k : ℕ) {x : E} (hx : x ∈ modSpan P B k) : P.T x ∈ modSpan P B k := by
  unfold modSpan at *
  refine Submodule.span_induction (p := fun x _ => P.T x ∈ span ℝ {x | ∃ i < k, ∃ j : ℕ, x = (P.T ^ j) (B i)})
    ?_ ?_ ?_ ?_ hx
  · rintro y ⟨i, hi, j, rfl⟩
    exact subset_span ⟨i, hi, j + 1, by rw [pow_succ', Module.End.mul_apply]⟩
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma B_mem_modSpan (P : Par E) (B : ℕ → E) {i k : ℕ} (h : i < k) : B i ∈ modSpan P B k :=
  subset_span ⟨i, h, 0, by simp⟩

/-- The Gram-Schmidt norms of a Siegel reduced prefix. -/
lemma gs_bound {B : ℕ → E} {m k : ℕ} (hS : Siegel B m) (hk : k ≤ m) (hk1 : 1 ≤ k) {X : ℝ}
    (hX : gsn B (k - 1) ≤ X) (hX0 : 0 ≤ X) (n : ℕ) (hkn : k ≤ n) :
    GSle B k ((Real.sqrt 2) ^ (n - 1) * X) := by
  intro i hi
  have h1 := hS i (k - 1) (by omega) (by omega)
  have h2 : (Real.sqrt 2) ^ (k - 1 - i) ≤ (Real.sqrt 2) ^ (n - 1) :=
    pow_le_pow_right₀ (by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)) (by omega)
  calc gsn B i ≤ (Real.sqrt 2) ^ (k - 1 - i) * gsn B (k - 1) := h1
    _ ≤ (Real.sqrt 2) ^ (n - 1) * X :=
        mul_le_mul h2 hX (by unfold gsn; positivity) (by positivity)

end U12Q2
