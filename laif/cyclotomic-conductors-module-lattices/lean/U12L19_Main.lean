import Mathlib
import U12L19_Basic
import U12L19_Deg
import U12L19_Norm
import U12L19_Gram
import U12L19_Nd
import U12L19_Nu
import U12L19_Latt
import U12L19_Any
import U12L19_ModLat
import U12L19_RdLat
import CycA
import CycC
import CycE
/-!
# Lemma 19 (cyclotomic subrings)

Let `c ≥ 3`, `n = φ(c)`, `R = Z[ζ_c]` with the norm of the Setting, `ν_d = (rd_{Q(ζ_d)}/φ(d))^(1/2)`,
and a chain `d_t = c`, `d_{i-1} = d_i / p_i` with `p_i` prime, `d_0 ∈ {1, 2}`. Put `R_i = Z[ζ_{d_i}]`
and `ζ_i = ζ^(c/d_i)`.

* (a) `R_i` is a direct summand of `R`. With the norm of `R` it is the lattice `Z[ζ_{d_i}]` with the
  norm of the Setting of conductor `d_i`, of normalized determinant `ν_{d_i}`, and `ν_{d_i} ≥ ν_c`.
* (b) `[Q(ζ_{d_i}) : Q(ζ_{d_{i-1}})]` is `p_i` or `p_i - 1`, at most `P(c)`.
* (c) If `(Y, ζ)` is a module lattice of conductor `c` and rank `k`, then `(Y, ζ_i)` is a module lattice
  of conductor `d_i` and rank `k n / φ(d_i)`, on the same Euclidean lattice, hence with the same
  canonical filtration.
-/

open Polynomial Algebra IntermediateField NumberField

set_option linter.unusedSectionVars false

namespace U12L19

/-- Hypothesis (discriminant of a cyclotomic field, classical, [5, Proposition 2.7] of the README):
`|Δ_{Q(ζ_e)}| = e^φ(e) ∏_{p ∣ e} p^(-φ(e)/(p-1))`, for a given conductor `e`. -/
def DiscrFormulaFor (e : ℕ) : Prop := ∀ [NeZero e], CycC.DiscrFormula e

/-- Lemma 19(a): direct summand, restriction of the norm, normalized determinant and `ν_{d_i} ≥ ν_c`. -/
theorem lemma19a {L : Type*} [Field L] [CharZero L] {c : ℕ} [NeZero c]
    [IsCyclotomicExtension {c} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ c)
    {t : ℕ} {d p : ℕ → ℕ} (h : CycE.IsChain c t d p) {i : ℕ} (hi : i ≤ t)
    (hc : DiscrFormulaFor c) (hdi : DiscrFormulaFor (d i)) :
    (∃ Q : Submodule ℤ (R ζ), IsCompl (RdIn c (d i) ζ) Q) ∧
    (∀ x y : Fd c (d i) ζ,
      form c L (x : L) (y : L) = Fform hζ (h.dvd' hi) x y) ∧
    Module.finrank ℤ ↥(Rd c (d i) ζ) = (d i).totient ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ ↥(Rd c (d i) ζ)),
      ndOfGram (Module.finrank ℤ ↥(Rd c (d i) ζ))
        (((gram c L (fun j => ((b j : ↥(Rd c (d i) ζ)) : L))).det : ℚ) : ℝ) = CycC.nu (d i)) ∧
    CycC.nu c ≤ CycC.nu (d i) := by
  have hdd := h.dvd' hi
  have hpos := h.pos (NeZero.ne c) hi
  haveI : NeZero (d i) := ⟨hpos.ne'⟩
  haveI := IsCyclotomicExtension.numberField {c} ℚ L
  haveI := Fd_isCyclotomic hζ hdd
  haveI := Fd_numberField hζ hdd
  refine ⟨Rd_directSummand hζ hdd, fun x y => ?_, finrank_Rd hζ hdd, fun b => nd_Rd_any hζ hdd b,
    nu_le_of_dvd hdd hc hdi⟩
  exact form_restrict (c := c) (d := d i) (Fd c (d i) ζ) x y

/-- Lemma 19(a), module lattice structure: `Z[ζ_{d_i}]` with the norm of `R` is a module lattice of
conductor `d_i` and rank one, with the isometry multiplication by `ζ_i = ζ^(c/d_i)`, and its form is the
restriction of the form of `R`. -/
theorem lemma19a_moduleLattice {L : Type} [Field L] [CharZero L] {c : ℕ} [NeZero c]
    [IsCyclotomicExtension {c} ℚ L] [NumberField L] {ζ : L} (hζ : IsPrimitiveRoot ζ c)
    {t : ℕ} {d p : ℕ → ℕ} (h : CycE.IsChain c t d p) {i : ℕ} (hi : i ≤ t) :
    ∃ M : CycA.ModLat (RdEuc hζ (h.dvd' hi)) (d i) 1,
      (∀ x : ↥(Rd c (d i) ζ), (M.ζ x : ↥(Rd c (d i) ζ)) = xiR ζ c (d i) * x) ∧
      (∀ x y : ↥(Rd c (d i) ζ), (RdEuc hζ (h.dvd' hi)).B x y = form c L (x : L) (y : L)) :=
  ⟨RdMod hζ (h.dvd' hi), fun x => rfl, fun x y => rfl⟩

/-- Lemma 19(b): the relative degrees along the chain. -/
theorem lemma19b {L : Type*} [Field L] [CharZero L] {c : ℕ} [NeZero c]
    [IsCyclotomicExtension {c} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ c)
    {t : ℕ} {d p : ℕ → ℕ} (h : CycE.IsChain c t d p) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ t) :
    Fd c (d (i - 1)) ζ ≤ Fd c (d i) ζ ∧
    ((IntermediateField.relfinrank (Fd c (d (i - 1)) ζ) (Fd c (d i) ζ) = p i ∨
      IntermediateField.relfinrank (Fd c (d (i - 1)) ζ) (Fd c (d i) ζ) = p i - 1) ∧
      IntermediateField.relfinrank (Fd c (d (i - 1)) ζ) (Fd c (d i) ζ) ≤ CycE.bigP c) :=
  lemma19b_fields hζ h h1 hi

/-- Lemma 19(c): `(Y, ζ^(c/d_i))` is a module lattice of conductor `d_i` and rank `k n / φ(d_i)` on the
same Euclidean lattice; every `ζ`-stable submodule is `ζ^(c/d_i)`-stable. -/
theorem lemma19c {c : ℕ} (hc : 0 < c) {t : ℕ} {d p : ℕ → ℕ} (h : CycE.IsChain c t d p)
    {i : ℕ} (hi : i ≤ t) {Y : CycA.EucLat} {k : ℕ} (M : CycA.ModLat Y c k) :
    ∃ M' : CycA.ModLat Y (d i) (k * (c.totient / (d i).totient)),
      M'.ζ = M.ζ ^ (c / d i) ∧
      (∀ S : Submodule ℤ Y.Λ, (∀ x ∈ S, M.ζ x ∈ S) → ∀ x ∈ S, M'.ζ x ∈ S) :=
  ⟨subLat M hc (h.dvd' hi), rfl, fun S hS => subLat_stable M hc (h.dvd' hi) S hS⟩

/-- Lemma 19. -/
theorem lemma19 {L : Type*} [Field L] [CharZero L] {c : ℕ} [NeZero c]
    [IsCyclotomicExtension {c} ℚ L] {ζ : L} (hζ : IsPrimitiveRoot ζ c)
    {t : ℕ} {d p : ℕ → ℕ} (h : CycE.IsChain c t d p)
    (hc : DiscrFormulaFor c) (hd : ∀ i, i ≤ t → DiscrFormulaFor (d i)) :
    (∀ i (hi : i ≤ t),
      (∃ Q : Submodule ℤ (R ζ), IsCompl (RdIn c (d i) ζ) Q) ∧
      (∀ x y : Fd c (d i) ζ, form c L (x : L) (y : L) = Fform hζ (h.dvd' hi) x y) ∧
      Module.finrank ℤ ↥(Rd c (d i) ζ) = (d i).totient ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ ↥(Rd c (d i) ζ)),
        ndOfGram (Module.finrank ℤ ↥(Rd c (d i) ζ))
          (((gram c L (fun j => ((b j : ↥(Rd c (d i) ζ)) : L))).det : ℚ) : ℝ) = CycC.nu (d i)) ∧
      CycC.nu c ≤ CycC.nu (d i)) ∧
    (∀ i, 1 ≤ i → i ≤ t →
      Fd c (d (i - 1)) ζ ≤ Fd c (d i) ζ ∧
      ((IntermediateField.relfinrank (Fd c (d (i - 1)) ζ) (Fd c (d i) ζ) = p i ∨
        IntermediateField.relfinrank (Fd c (d (i - 1)) ζ) (Fd c (d i) ζ) = p i - 1) ∧
        IntermediateField.relfinrank (Fd c (d (i - 1)) ζ) (Fd c (d i) ζ) ≤ CycE.bigP c)) ∧
    (∀ i, i ≤ t → ∀ {Y : CycA.EucLat} {k : ℕ} (M : CycA.ModLat Y c k),
      ∃ M' : CycA.ModLat Y (d i) (k * (c.totient / (d i).totient)),
        M'.ζ = M.ζ ^ (c / d i) ∧
        (∀ S : Submodule ℤ Y.Λ, (∀ x ∈ S, M.ζ x ∈ S) → ∀ x ∈ S, M'.ζ x ∈ S)) :=
  ⟨fun i hi => lemma19a hζ h hi hc (hd i hi), fun i h1 hi => lemma19b hζ h h1 hi,
    fun i hi Y k M => lemma19c (Nat.pos_of_ne_zero (NeZero.ne c)) h hi M⟩

end U12L19
