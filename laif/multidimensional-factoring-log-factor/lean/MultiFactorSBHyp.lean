import Mathlib
import MultiFactorSBChar
namespace MultiFactor

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The character sums `F_{χ,H}(c) = ∏_i ∑_{|h| ≤ H} χ(c_i)^h` for units `c_1, ..., c_n`. -/
noncomputable def FU {N : ℕ} (χ : DirichletCharacter ℂ N) (H : ℕ) {n : ℕ}
    (c : Fin n → (ZMod N)ˣ) : ℂ :=
  ∏ i, ∑ h ∈ Icc (-(H : ℤ)) H, (χ ((c i : (ZMod N)ˣ) : ZMod N)) ^ h

/-- The cube `[-H, H]^n` of integer vectors. -/
def cube (n H : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Icc (-(H : ℤ)) H

/-- The number of points of a lattice `Λ ⊂ ℤ^n` in the cube `[-H, H]^n`. -/
noncomputable def cubeCount {n : ℕ} (Λ : AddSubgroup (Fin n → ℤ)) (H : ℕ) : ℕ :=
  ((cube n H).filter (fun v => v ∈ Λ)).card

/-- `K(m) = |{g ∈ (ℤ/Nℤ)^× : g^m = 1}|`, the size of the kernel of the `m`-th power map. -/
noncomputable def Kfun (N m : ℕ) : ℕ := Nat.card {g : (ZMod N)ˣ // g ^ m = 1}

/-- The exponent `m_p`: the largest `m ≥ 0` with `K(p^m) ≥ p^{d m / 10}` ([1, Lemma 3.4]).
(The search is bounded by `10 N`, which no admissible `m` exceeds since `K(p^m) ≤ N`.) -/
noncomputable def mp (N d p : ℕ) : ℕ :=
  Nat.findGreatest (fun m => (p : ℝ) ^ ((d : ℝ) * m / 10) ≤ (Kfun N (p ^ m) : ℝ)) (10 * N)

/-- `M_* = M_*(N) = ∏_p p^{m_p}` of [1, Lemma 3.4] (only the primes `p ≤ N` contribute). -/
noncomputable def Mstar (N d : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, p ^ mp N d p

lemma Mstar_pos (N d : ℕ) : 1 ≤ Mstar N d :=
  Finset.prod_pos (fun p hp => pow_pos (Nat.Prime.pos (Finset.mem_filter.mp hp).2) _)

/-- [1, Lemma 3.4]: with `M_* = ∏_p p^{m_p}`, (1) `M_* ≤ e^{10 d}` and (2) `K(M_* h) / K(M_*) ≤
h^{d/10}` for every `h ≥ 1`. In [1] the lemma is stated for `d = ⌈√(log N)⌉`; its proof uses `d`
only through `N ≤ e^{d²}`, which is the hypothesis here. -/
def Lemma34 : Prop :=
  ∀ (N : ℕ) [NeZero N] (d : ℕ), 1 ≤ d → (N : ℝ) ≤ Real.exp ((d : ℝ) ^ 2) →
    (Mstar N d : ℝ) ≤ Real.exp (10 * (d : ℝ)) ∧
      ∀ h : ℕ, 1 ≤ h →
        (Kfun N (Mstar N d * h) : ℝ) ≤ (Kfun N (Mstar N d) : ℝ) * (h : ℝ) ^ ((d : ℝ) / 10)

/-- [1, Lemma 3.7]: for `b_1, ..., b_n` in `G = (ℤ/Nℤ)^×` the number of `e ∈ ℤ^n ∩ [-H,H]^n` with
`∏ b_i^{M e_i} = 1` equals `|Ĝ^M|^{-1} ∑_{χ ∈ Ĝ^M} F_{χ,H}(b)`, where `Ĝ^M` is the group of
`M`-th powers of characters (the dual of the group of `M`-th powers of `G`). -/
def Lemma37 : Prop :=
  ∀ (N : ℕ) [NeZero N] (n M H : ℕ), 1 ≤ n → 1 ≤ M → 1 ≤ H → ∀ c : Fin n → (ZMod N)ˣ,
    ((cubeCount (relLat fun i => c i ^ M) H : ℕ) : ℂ) =
      ((Ghat N M).card : ℂ)⁻¹ * ∑ χ ∈ Ghat N M, FU χ H c

/-- [1, Lemma 3.8] (main term), with the constant `C`: uniformly (absolute constant `C`) for integers `H ≥ e^{31 n}`,
`|Ĝ^M|^{-1} ∑_{χ∈Ĝ^M} F_{χ,H}(c) = (1 + O(e^{31 n}/H)) (2H+1)^n / |⟨c_1^M, ..., c_n^M⟩|
  + O(|Ĝ^M|^{-1} ∑_{χ ∈ Ĝ^M, ord χ ≥ e^{10 n}} |F_{χ,H}(c)|)`. -/
def Lemma38At (C : ℝ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (n M H : ℕ), 1 ≤ n → 1 ≤ M →
    Real.exp (31 * (n : ℝ)) ≤ H → ∀ c : Fin n → (ZMod N)ˣ, ∃ E₁ E₂ : ℂ,
      ‖E₁‖ ≤ C * (Real.exp (31 * (n : ℝ)) / H) ∧
      ‖E₂‖ ≤ C * (((Ghat N M).card : ℝ)⁻¹ *
        ∑ χ ∈ (Ghat N M).filter (fun χ => Real.exp (10 * (n : ℝ)) ≤ (orderOf χ : ℝ)),
          ‖FU χ H c‖) ∧
      ((Ghat N M).card : ℂ)⁻¹ * ∑ χ ∈ Ghat N M, FU χ H c =
        (1 + E₁) * ((((2 * H + 1) ^ n : ℕ) : ℂ) / (subOrd fun i => c i ^ M : ℕ)) + E₂

/-- [1, Lemma 3.8] with an absolute constant. -/
def Lemma38 : Prop := ∃ C : ℝ, 0 ≤ C ∧ Lemma38At C

/-- [1, Lemma 3.16], for a sublattice `Λ ⊂ ℤ^n` of finite index (so `vol(ℝ^n/Λ)` is the index)
and integers `2 ≤ H₀ < H₁` with `H₀ ∣ H₁`: if `|Λ ∩ [-H_i,H_i]^n| = θ_i (2H_i+1)^n / vol` with
`θ₀, θ₁ > 0` and `H₁/H₀ > (θ₀/θ₁) · n · (5/2)^n`, then `Λ ∩ [-H₁,H₁]^n` contains `n` linearly
independent vectors. -/
def Lemma316 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ Λ : AddSubgroup (Fin n → ℤ), Λ.index ≠ 0 →
    ∀ H₀ H₁ : ℕ, 2 ≤ H₀ → H₀ < H₁ → H₀ ∣ H₁ → ∀ θ₀ θ₁ : ℝ, 0 < θ₀ → 0 < θ₁ →
      (cubeCount Λ H₀ : ℝ) = θ₀ * (2 * (H₀ : ℝ) + 1) ^ n / Λ.index →
      (cubeCount Λ H₁ : ℝ) = θ₁ * (2 * (H₁ : ℝ) + 1) ^ n / Λ.index →
      θ₀ / θ₁ * ((n : ℝ) * (5 / 2) ^ n) < (H₁ : ℝ) / H₀ →
      ∃ v : Fin n → (Fin n → ℤ), (∀ k, v k ∈ Λ) ∧ (∀ k j, |v k j| ≤ H₁) ∧
        LinearIndependent ℝ (fun k => fun j => ((v k j : ℤ) : ℝ))

/-- [1, Lemma 3.17] (Mahler), for sublattices of `ℤ^n` of finite index: if `M Λ₁ ⊂ Λ₂` and `Λ₁`
contains `n` linearly independent vectors with sup norm `≤ H`, then `Λ₂` has a basis of vectors of
Euclidean norm `≤ n^{3/2} M H`. -/
def Lemma317 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ Λ₁ Λ₂ : AddSubgroup (Fin n → ℤ), Λ₁.index ≠ 0 → Λ₂.index ≠ 0 →
    ∀ M : ℕ, 1 ≤ M → (∀ v ∈ Λ₁, (M : ℤ) • v ∈ Λ₂) → ∀ H : ℝ, 0 < H →
      ∀ v : Fin n → (Fin n → ℤ), (∀ k, v k ∈ Λ₁) → (∀ k j, |((v k j : ℤ) : ℝ)| ≤ H) →
        LinearIndependent ℝ (fun k => fun j => ((v k j : ℤ) : ℝ)) →
        HasShortBasis n (fun w => w ∈ Λ₂) (Real.sqrt n ^ 3 * M * H)

/-- `d = ⌈√(log N)⌉`, the parameter of [1, Section 3]. -/
noncomputable def dN (N : ℕ) : ℕ := ⌈Real.sqrt (Real.log N)⌉₊

/-- [1, Prop. 3.14] (large-order characters), in its original form: for `N > 2`, `d = ⌈√log N⌉`,
`X = d^{10 d}`, and `b_1, ..., b_d` i.i.d. uniform in the primes `≤ X` not dividing `N`, for every
`H ≥ e^{10 d}`
`∑_{χ ∈ Ĝ^{M_*}, ord χ ≥ e^{10 d}} (E |F_{χ,H}(b_1, ..., b_d)|²)^{1/2} ≪ d^{-2d} H^d`. -/
def Prop314 : Prop :=
  ∃ A : ℝ, ∀ (N : ℕ) [NeZero N], 2 < N → ∀ H : ℕ, Real.exp (10 * (dN N : ℝ)) ≤ H →
    ∑ χ ∈ (Ghat N (Mstar N (dN N))).filter
        (fun χ => Real.exp (10 * (dN N : ℝ)) ≤ (orderOf χ : ℝ)),
      Real.sqrt (avgR (Fintype.piFinset fun _ : Fin (dN N) => primesUpTo N (dN N ^ (10 * dN N)))
        (fun b => ‖Fchar χ H (dN N) b‖ ^ 2)) ≤
      A * (dN N : ℝ) ^ (-(2 * (dN N : ℝ))) * (H : ℝ) ^ (dN N)

/-- [1, Thm 3.18], in its original form: for `N > 2`, `d = ⌈√log N⌉`, `X = d^{10 d}`, `b_1, ..., b_d`
i.i.d. uniform in the primes `≤ X` not dividing `N`, and arbitrary (possibly dependent on `b`)
`x_1, ..., x_r` in `(ℤ/Nℤ)^×`, with probability `1 + O(d^{-d})` the lattice `L` has a basis of
vectors of Euclidean norm `≪ e^{42 (d + r)}`. -/
def Thm318 : Prop :=
  ∃ A : ℝ, ∀ (N : ℕ) [NeZero N], 2 < N → ∀ r : ℕ,
    ∀ x : (Fin (dN N) → ℕ) → Fin r → (ZMod N)ˣ,
      (1 - A * (dN N : ℝ) ^ (-(dN N : ℝ))) *
        ((Fintype.piFinset fun _ : Fin (dN N) => primesUpTo N (dN N ^ (10 * dN N))).card : ℝ) ≤
      (((Fintype.piFinset fun _ : Fin (dN N) => primesUpTo N (dN N ^ (10 * dN N))).filter
        (fun b => HasShortBasis (dN N + r) (InRel N (dN N) r b (x b))
          (A * Real.exp (42 * ((dN N : ℝ) + r))))).card : ℝ)

end MultiFactor
