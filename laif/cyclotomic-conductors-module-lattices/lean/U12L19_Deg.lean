import Mathlib
import U12L19_Basic
import CycE
/-!
# Degrees along the chain of cyclotomic subfields

For `d ∣ c` the field `Q(ζ^(c/d))` is cyclotomic of conductor `d` and degree `φ(d)` over `Q`. Along
a chain `d_t = c`, `d_{i-1} p_i = d_i`, the relative degrees are `p_i` or `p_i - 1`.
-/

open Polynomial Algebra IntermediateField

set_option linter.unusedSectionVars false

namespace U12L19

variable {L : Type*} [Field L] [CharZero L] {c : ℕ} [NeZero c] [IsCyclotomicExtension {c} ℚ L]

lemma neZero_of_dvd {d : ℕ} (hd : d ∣ c) : NeZero d :=
  ⟨(Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne c))).ne'⟩

/-- `Q(ζ^(c/d))` is cyclotomic of conductor `d`. -/
theorem Fd_isCyclotomic {ζ : L} (hζ : IsPrimitiveRoot ζ c) {d : ℕ} (hd : d ∣ c) :
    IsCyclotomicExtension {d} ℚ (Fd c d ζ) := by
  have := neZero_of_dvd hd
  have := IsCyclotomicExtension.numberField {c} ℚ L
  exact (isPrimitiveRoot_sub hζ hd).intermediateField_adjoin_isCyclotomicExtension ℚ

/-- `[Q(ζ^(c/d)) : Q] = φ(d)`. -/
theorem finrank_Fd {ζ : L} (hζ : IsPrimitiveRoot ζ c) {d : ℕ} (hd : d ∣ c) :
    Module.finrank ℚ (Fd c d ζ) = d.totient := by
  have := neZero_of_dvd hd
  have := Fd_isCyclotomic hζ hd
  exact IsCyclotomicExtension.Rat.finrank d _

theorem Fd_mono {ζ : L} {a b : ℕ} (hab : a ∣ b) (hb : b ∣ c) (ha : 0 < a) (hb0 : 0 < b) :
    Fd c a ζ ≤ Fd c b ζ := by
  unfold Fd
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  obtain ⟨k, rfl⟩ := hb
  obtain ⟨m, rfl⟩ := hab
  have hexp : a * m * k / a = (a * m * k / (a * m)) * (a * m / a) := by
    rw [Nat.mul_div_cancel_left m ha, Nat.mul_div_cancel_left k hb0, mul_assoc,
      Nat.mul_div_cancel_left (m * k) ha, mul_comm]
  change ζ ^ (a * m * k / a) ∈ Fd (a * m * k) (a * m) ζ
  rw [hexp, pow_mul]
  have hmem : ζ ^ (a * m * k / (a * m)) ∈ Fd (a * m * k) (a * m) ζ :=
    IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  exact pow_mem hmem _


lemma relfinrank_mul_finrank [FiniteDimensional ℚ L] {A B : IntermediateField ℚ L} (h : A ≤ B) :
    IntermediateField.relfinrank A B * Module.finrank ℚ A = Module.finrank ℚ B := by
  have h1 := IntermediateField.relfinrank_mul_finrank_top h
  have h2 := Module.finrank_mul_finrank ℚ A L
  have h3 := Module.finrank_mul_finrank ℚ B L
  have hpos : 0 < Module.finrank B L := Module.finrank_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc IntermediateField.relfinrank A B * Module.finrank ℚ A * Module.finrank B L
      = Module.finrank ℚ A * (IntermediateField.relfinrank A B * Module.finrank B L) := by ring
    _ = Module.finrank ℚ B * Module.finrank B L := by rw [h1, h2, h3]

/-- Lemma 19(b): along the chain the fields increase and the relative degree is `p_i` or `p_i - 1`,
at most `P(c)`. -/
theorem lemma19b_fields {ζ : L} (hζ : IsPrimitiveRoot ζ c) {t : ℕ} {d p : ℕ → ℕ}
    (h : CycE.IsChain c t d p) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ t) :
    Fd c (d (i - 1)) ζ ≤ Fd c (d i) ζ ∧
    ((IntermediateField.relfinrank (Fd c (d (i - 1)) ζ) (Fd c (d i) ζ) = p i ∨
      IntermediateField.relfinrank (Fd c (d (i - 1)) ζ) (Fd c (d i) ζ) = p i - 1) ∧
      IntermediateField.relfinrank (Fd c (d (i - 1)) ζ) (Fd c (d i) ζ) ≤ CycE.bigP c) := by
  have have_ := IsCyclotomicExtension.numberField {c} ℚ L
  have hc := NeZero.ne c
  have hs := h.step i h1 hi
  have hdv : d (i - 1) ∣ d i := Dvd.intro _ hs.2
  have hdi : d i ∣ c := h.dvd' hi
  have hpos1 := h.pos hc (show i - 1 ≤ t by omega)
  have hpos2 := h.pos hc hi
  have hle := Fd_mono (ζ := ζ) hdv hdi hpos1 hpos2
  refine ⟨hle, ?_⟩
  have hm := relfinrank_mul_finrank hle
  rw [finrank_Fd hζ hdi, finrank_Fd hζ ((hdv.trans hdi))] at hm
  obtain ⟨hdeg, hbd⟩ := CycE.lemma19b_degree h hc h1 hi
  have hφpos : 0 < (d (i - 1)).totient := Nat.totient_pos.2 hpos1
  set r := IntermediateField.relfinrank (Fd c (d (i - 1)) ζ) (Fd c (d i) ζ)
  refine ⟨?_, ?_⟩
  · rcases hdeg with h' | h'
    · left; apply Nat.eq_of_mul_eq_mul_right hφpos; rw [hm, h']
    · right; apply Nat.eq_of_mul_eq_mul_right hφpos; rw [hm, h']
  · apply Nat.le_of_mul_le_mul_right _ hφpos
    rw [hm]; exact hbd

end U12L19
