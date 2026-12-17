import Mathlib
import U04T1_SB1
namespace U04T1

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

/-- Parameters of the short basis theorem: `T = ⌈e^{10 d}⌉`, `H₀ = 6 s T³`, `Λ = 2^{s+3} s`,
`H₁ = Λ H₀`, where `s = d + r`. -/
noncomputable def Tpar (d : ℕ) : ℕ := ⌈Real.exp (10 * (d : ℝ))⌉₊
noncomputable def H0par (d r : ℕ) : ℕ := 6 * (d + r) * (Tpar d) ^ 3
def Lampar (d r : ℕ) : ℕ := 2 ^ (d + r + 3) * (d + r)
noncomputable def H1par (d r : ℕ) : ℕ := Lampar d r * H0par d r

lemma Tpar_pos (d : ℕ) : 1 ≤ Tpar d := by
  unfold Tpar
  have : (1 : ℝ) ≤ Real.exp (10 * (d : ℝ)) := Real.one_le_exp (by positivity)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'

lemma exp_le_H0par (d r : ℕ) (hd : 1 ≤ d) : Real.exp (10 * (d : ℝ)) ≤ (H0par d r : ℝ) := by
  have h1 : Real.exp (10 * (d : ℝ)) ≤ (Tpar d : ℝ) := Nat.le_ceil _
  have h2 : Tpar d ≤ H0par d r := by
    unfold H0par
    have := Tpar_pos d
    calc Tpar d = 1 * 1 * Tpar d ^ 1 := by ring
      _ ≤ 6 * (d + r) * Tpar d ^ 3 := by
          apply Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right this (by norm_num))
  exact h1.trans (by exact_mod_cast h2)

lemma H0par_le_H1par (d r : ℕ) (hd : 1 ≤ d) : H0par d r ≤ H1par d r := by
  unfold H1par Lampar
  have : 1 ≤ 2 ^ (d + r + 3) * (d + r) := Nat.mul_pos (by positivity) (by omega)
  nlinarith

/-- Deterministic core: on the good event the lattice contains `s` independent short vectors. -/
theorem exists_family {N d r : ℕ} [NeZero N] (hd : 6 ≤ d) (b : Fin d → ℕ)
    (hb : ∀ i, IsUnit ((b i : ℕ) : ZMod N)) (x : Fin r → (ZMod N)ˣ)
    (hZ0 : Zsum N d (H0par d r) b ≤ (d : ℝ) ^ (-(d : ℝ)) * (2 * (H0par d r : ℝ) + 1) ^ d)
    (hZ1 : Zsum N d (H1par d r) b ≤ (d : ℝ) ^ (-(d : ℝ)) * (2 * (H1par d r : ℝ) + 1) ^ d) :
    ∃ g : Fin (d + r) → (Fin (d + r) → ℤ), (∀ k, g k ∈ relLat (cU b x)) ∧
      (∀ k j, |((g k j : ℤ) : ℝ)| ≤ (H1par d r : ℝ)) ∧
      LinearIndependent ℝ (fun k => fun j => ((g k j : ℤ) : ℝ)) := by
  by_contra hno
  set s := d + r with hs
  have hs1 : 1 ≤ s := by omega
  set L := relLat (cU b x) with hL
  set H0 := H0par d r with hH0
  set H1 := H1par d r with hH1
  have hH1e : H1 = Lampar d r * H0 := rfl
  set E := (cube s H1).filter (· ∈ L) with hE
  have hno' : ¬ ∃ g : Fin s → (Fin s → ℤ), (∀ k, g k ∈ E) ∧
      LinearIndependent ℝ (fun k => fun j => ((g k j : ℤ) : ℝ)) := by
    rintro ⟨g, hg, hli⟩
    apply hno
    refine ⟨g, fun k => (Finset.mem_filter.mp (hg k)).2, fun k j => ?_, hli⟩
    have := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp (hg k)).1) j
    rw [mem_Icc] at this
    have h1 : ((-(H1 : ℤ) : ℤ) : ℝ) ≤ ((g k j : ℤ) : ℝ) := by exact_mod_cast this.1
    have h2 : ((g k j : ℤ) : ℝ) ≤ ((H1 : ℤ) : ℝ) := by exact_mod_cast this.2
    push_cast at h1 h2
    exact abs_le.mpr ⟨h1, h2⟩
  obtain ⟨v, hv0, hv⟩ := hyperplane_of_not_indep E hno'
  have hhyp := cube_count_hyperplane hs1 L H0 (Lampar d r) (by
      have := Tpar_pos d; show 0 < H0par d r; unfold H0par; positivity) v hv0
    (fun e he hecube => hv e (by rw [hE, mem_filter]; exact ⟨hH1e ▸ hecube, he⟩))
  rw [← hH1e] at hhyp
  have t0 := two_sided hd b hb x H0 le_rfl hZ0
  have t1 := two_sided hd b hb x H1 (by
    have := H0par_le_H1par d r (by omega); exact this) hZ1
  rw [abs_le] at t0 t1
  set p : ℝ := ((perp (cU b x)).card : ℝ) with hp
  have hp0 : 0 < p := by show (0:ℝ) < ((perp (cU b x)).card : ℝ); exact_mod_cast perp_card_pos (cU b x)
  set a0 : ℝ := (cubeCount L H0 : ℝ)
  set a1 : ℝ := (cubeCount L H1 : ℝ)
  set φ : ℝ := (N.totient : ℝ)
  have hφ : 0 < φ := by show (0:ℝ) < (N.totient : ℝ); exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  have hK : a1 ≤ (s : ℝ) * ((2 * Lampar d r + 1 : ℕ) : ℝ) ^ (s - 1) * a0 := by
    have := (Nat.cast_le (α := ℝ)).mpr hhyp
    push_cast at this ⊢
    exact this
  set q0 : ℝ := 2 * (H0 : ℝ) + 1
  set q1 : ℝ := 2 * (H1 : ℝ) + 1
  set K : ℝ := (s : ℝ) * ((2 * Lampar d r + 1 : ℕ) : ℝ) ^ (s - 1)
  have hK0 : 0 ≤ K := by positivity
  have h1 : (2 / 3) * (p * q1 ^ s) ≤ φ * a1 := by linarith [t1.1, t1.2]
  have h2 : φ * a0 ≤ (4 / 3) * (p * q0 ^ s) := by linarith [t0.1, t0.2]
  have h3 : φ * a1 ≤ φ * (K * a0) := mul_le_mul_of_nonneg_left (by linarith) hφ.le
  have h4 : (2 / 3) * (p * q1 ^ s) ≤ K * ((4 / 3) * (p * q0 ^ s)) := by
    calc _ ≤ φ * a1 := h1
      _ ≤ φ * (K * a0) := h3
      _ = K * (φ * a0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hK0
  have h5 : q1 ^ s ≤ 2 * K * q0 ^ s := by
    have : p * (q1 ^ s) ≤ p * (2 * K * q0 ^ s) := by nlinarith
    exact le_of_mul_le_mul_left this hp0
  apply contra_numeric s (Lampar d r) H0 hs1 rfl (by
    show s ≤ H0par d r
    unfold H0par
    have := Tpar_pos d
    calc s = s * 1 * 1 := by ring
      _ ≤ 6 * s * Tpar d ^ 3 := by
          apply Nat.mul_le_mul (by omega) (Nat.one_le_pow _ _ (by omega))) 
  have e1 : ((2 * (Lampar d r * H0) + 1 : ℕ) : ℝ) = q1 := by
    simp only [q1, hH1e]; push_cast; ring
  have e0 : ((2 * H0 + 1 : ℕ) : ℝ) = q0 := by simp only [q0]; push_cast; ring
  rw [e1, e0]
  exact h5

end U04T1
