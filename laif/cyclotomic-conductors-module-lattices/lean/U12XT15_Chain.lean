import Mathlib
import CycD
import U12XT15_Field
/-! # Subfields of `Q(ζ_p)^+` of every degree dividing `(p-1)/2`

For a prime `p ≥ 5` and `N' ∣ (p-1)/2` the subgroup `H = ⟨g^{N'}⟩` of `(Z/pZ)^*` has index `N'` and
contains `-1`; the fixed fields `F_H` increase with `N'` along divisibility. -/
open CycD NumberField Module IntermediateField

namespace U12XT15

section
variable (p : ℕ) [hp : Fact p.Prime]

lemma card_units_zmod : Nat.card (ZMod p)ˣ = p - 1 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units p]

lemma p_sub_one_even (h5 : 5 ≤ p) : 2 ∣ p - 1 := by
  rcases hp.out.eq_two_or_odd' with h | h
  · omega
  · obtain ⟨m, hm⟩ := h; exact ⟨m, by omega⟩

lemma orderOf_gen (g : (ZMod p)ˣ) (hg : ∀ u, u ∈ Subgroup.zpowers g) : orderOf g = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, card_units_zmod]

lemma neg_one_eq_pow (h5 : 5 ≤ p) (g : (ZMod p)ˣ) (hg : ∀ u, u ∈ Subgroup.zpowers g) :
    (-1 : (ZMod p)ˣ) = g ^ ((p - 1) / 2) := by
  have hord := orderOf_gen p g hg
  have h2 := p_sub_one_even p h5
  have hsq : (g ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel h2]
    rw [← hord]; exact pow_orderOf_eq_one g
  have hne : g ^ ((p - 1) / 2) ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hord] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  have hx : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
    have := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hsq
    simpa using this
  have hx' : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) = 1 ∨
      ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) = -1 := by
    rw [← mul_self_eq_one_iff]; rwa [sq] at hx
  rcases hx' with h | h
  · exact absurd (Units.ext (by simpa using h)) hne
  · exact (Units.ext (by simpa using h.symm))

/-- For a generator `g` of `(Z/pZ)^*` and `N' ∣ (p-1)/2`, the subgroup `H = ⟨g^{N'}⟩` has index `N'` and
contains `-1`. -/
theorem periodData_zpowers (h5 : 5 ≤ p) (g : (ZMod p)ˣ) (hg : ∀ u, u ∈ Subgroup.zpowers g) (N' : ℕ)
    (hN' : N' ∣ (p - 1) / 2) : PeriodData p g (Subgroup.zpowers (g ^ N')) N' := by
  have hord := orderOf_gen p g hg
  have h2 := p_sub_one_even p h5
  have hN'pos : 0 < N' := Nat.pos_of_dvd_of_pos hN' (by omega)
  have hN'dvd : N' ∣ p - 1 := by
    refine hN'.trans ?_
    exact Nat.div_dvd_of_dvd h2
  refine ⟨fun u => hg u, ?_, ?_⟩
  · have hc : Nat.card (Subgroup.zpowers (g ^ N')) = (p - 1) / N' := by
      rw [Nat.card_zpowers, orderOf_pow_of_dvd hN'pos.ne' (by rw [hord]; exact hN'dvd), hord]
    have := Subgroup.card_mul_index (Subgroup.zpowers (g ^ N'))
    rw [hc, card_units_zmod] at this
    have hq : (p - 1) / N' * N' = p - 1 := Nat.div_mul_cancel hN'dvd
    have hpos : 0 < (p - 1) / N' := Nat.div_pos (Nat.le_of_dvd (by omega) hN'dvd) hN'pos
    exact Nat.eq_of_mul_eq_mul_left hpos (this.trans hq.symm)
  · rw [neg_one_eq_pow p h5 g hg]
    obtain ⟨m, hm⟩ := hN'
    rw [hm, pow_mul g]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) m



theorem periodData_of_dvd (h5 : 5 ≤ p) (N' : ℕ) (hN' : N' ∣ (p - 1) / 2) :
    ∃ g : (ZMod p)ˣ, PeriodData p g (Subgroup.zpowers (g ^ N')) N' := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  exact ⟨g, periodData_zpowers p h5 g (fun u => hg u) N' hN'⟩

variable {K : Type*} [Field K] [CharZero K] [IsCyclotomicExtension {p} ℚ K] [FiniteDimensional ℚ K]

lemma FF_mono {H H' : Subgroup (ZMod p)ˣ} (h : H ≤ H') : FF p (K := K) H' ≤ FF p (K := K) H := by
  intro x hx
  rw [FF, IntermediateField.mem_fixedField_iff] at hx ⊢
  intro σ hσ
  obtain ⟨h0, hh0, rfl⟩ := Subgroup.mem_map.1 hσ
  exact hx _ (Subgroup.mem_map.2 ⟨h0, h hh0, rfl⟩)

lemma zpowers_pow_le (g : (ZMod p)ˣ) {a b : ℕ} (hab : a ∣ b) :
    Subgroup.zpowers (g ^ b) ≤ Subgroup.zpowers (g ^ a) := by
  obtain ⟨m, rfl⟩ := hab
  rw [Subgroup.zpowers_le, pow_mul g]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) m

/-- Along divisibility of degrees, the fields `F_{⟨g^{N'}⟩}` increase: `N' ∣ N''` gives `F_{N'} ≤ F_{N''}`. -/
theorem FF_chain_mono (g : (ZMod p)ˣ) {a b : ℕ} (hab : a ∣ b) :
    FF p (K := K) (Subgroup.zpowers (g ^ a)) ≤ FF p (K := K) (Subgroup.zpowers (g ^ b)) :=
  FF_mono p (zpowers_pow_le p g hab)

end
end U12XT15
