import Mathlib
import U04T1_Model
import MultiFactorSBStep
namespace U04T1
open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

/-- `v` lies in the `ℤ`-span of the list of vectors `Bl`. -/
def InSpan {D : ℕ} (Bl : List (Fin D → ℤ)) (v : Fin D → ℤ) : Prop :=
  ∃ a : Fin Bl.length → ℤ, v = ∑ i, a i • Bl[i]

lemma IsLatBasis.mem_iff {D : ℕ} {Bl : List (Fin D → ℤ)} {Λ : AddSubgroup (Fin D → ℤ)}
    (h : IsLatBasis Bl Λ) (v : Fin D → ℤ) : v ∈ Λ ↔ InSpan Bl v := h.2 v

/-- The vector `(0, …, 0, l_1, …, l_r)` of `ℤ^{d+r}`. -/
def vecEnd (d : ℕ) {r : ℕ} (l : Fin r → ℤ) : Fin (d + r) → ℤ := Fin.append (fun _ : Fin d => (0 : ℤ)) l

lemma mem_relLat_vecEnd {N d r : ℕ} (b : Fin d → ℕ) (x : Fin r → (ZMod N)ˣ) (l : Fin r → ℤ) :
    vecEnd d l ∈ relLat (cU b x) ↔ ∏ j, x j ^ l j = 1 := by
  rw [mem_relLat, Fin.prod_univ_add]
  simp [vecEnd, cU, Fin.append_left, Fin.append_right]

/-- The order readout: the least positive `t` such that `(0, …, 0, t)` lies in the span of the
basis. -/
noncomputable def ordRead {d : ℕ} (Bl : List (Fin (d + 1) → ℤ)) : Option ℕ :=
  if h : ∃ t : ℕ, 0 < t ∧ InSpan Bl (vecEnd d (fun _ : Fin 1 => (t : ℤ))) then some (Nat.find h)
  else none

/-- Divisors: `g` is a non-trivial divisor of `N`. -/
def NontrivDiv (N g : ℕ) : Prop := 1 < g ∧ g < N ∧ g ∣ N

/-- The factoring step of the algorithm: from a basis of the relation lattice compute the order `r`
of `x`, and if `r` is even output `gcd(N, x^{r/2} - 1)`. -/
noncomputable def factorRead (N : ℕ) {d : ℕ} (x : (ZMod N)ˣ) (Bl : List (Fin (d + 1) → ℤ)) :
    Option ℕ :=
  match ordRead Bl with
  | none => none
  | some r => if Even r then some (Nat.gcd N (((x : ZMod N) ^ (r / 2) - 1 : ZMod N).val)) else none

/-- The discrete logarithm readout: some `f` with `(0, …, 0, f, -1)` in the span of the basis. -/
noncomputable def dlogRead {d : ℕ} (Bl : List (Fin (d + 2) → ℤ)) : Option ℤ :=
  if h : ∃ f : ℤ, InSpan Bl (vecEnd d (![f, -1] : Fin 2 → ℤ)) then some (Classical.choose h) else none

lemma ordRead_eq {N d : ℕ} [NeZero N] (b : Fin d → ℕ) (x : (ZMod N)ˣ) (Bl : List (Fin (d + 1) → ℤ))
    (hB : IsLatBasis Bl (relLat (cU b (fun _ : Fin 1 => x)))) : ordRead Bl = some (orderOf x) := by
  have key : ∀ t : ℕ, InSpan Bl (vecEnd d (fun _ : Fin 1 => (t : ℤ))) ↔ x ^ t = 1 := by
    intro t
    rw [← hB.mem_iff, mem_relLat_vecEnd]
    simp
  unfold ordRead
  have hex : ∃ t : ℕ, 0 < t ∧ InSpan Bl (vecEnd d (fun _ : Fin 1 => (t : ℤ))) :=
    ⟨orderOf x, orderOf_pos x, (key _).mpr (pow_orderOf_eq_one x)⟩
  rw [dif_pos hex]
  congr 1
  apply le_antisymm
  · exact Nat.find_min' hex ⟨orderOf_pos x, (key _).mpr (pow_orderOf_eq_one x)⟩
  · have := Nat.find_spec hex
    exact orderOf_le_of_pow_eq_one this.1 ((key _).mp this.2)

lemma dlogRead_spec {N d : ℕ} [NeZero N] (b : Fin d → ℕ) (g y : (ZMod N)ˣ)
    (Bl : List (Fin (d + 2) → ℤ)) (hB : IsLatBasis Bl (relLat (cU b ![g, y])))
    (hy : y ∈ Subgroup.zpowers g) : ∃ f, dlogRead Bl = some f ∧ g ^ f = y := by
  have key : ∀ f : ℤ, InSpan Bl (vecEnd d (![f, -1] : Fin 2 → ℤ)) ↔ g ^ f = y := by
    intro f
    rw [← hB.mem_iff, mem_relLat_vecEnd]
    simp [Fin.prod_univ_two]
    constructor
    · intro h; exact (mul_inv_eq_one.mp h)
    · intro h; rw [h]; simp
  obtain ⟨f0, hf0⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hex : ∃ f : ℤ, InSpan Bl (vecEnd d (![f, -1] : Fin 2 → ℤ)) := ⟨f0, (key f0).mpr hf0⟩
  refine ⟨Classical.choose hex, ?_, (key _).mp (Classical.choose_spec hex)⟩
  unfold dlogRead; rw [dif_pos hex]

/-- The element `x` of `(ℤ/Nℤ)^×` has a non-trivial square root of `1` in the group it generates. -/
def NontrivSqrt {N : ℕ} (x : (ZMod N)ˣ) : Prop :=
  ∃ s ∈ Subgroup.zpowers x, s ^ 2 = 1 ∧ s ≠ 1 ∧ s ≠ -1

lemma nontrivSqrt_half {N : ℕ} [NeZero N] (x : (ZMod N)ˣ) (hZ : NontrivSqrt x) :
    ∃ h : ℕ, orderOf x = 2 * h ∧ (x ^ h) ^ 2 = 1 ∧ x ^ h ≠ 1 ∧ x ^ h ≠ -1 := by
  obtain ⟨s, hs, hs2, hs1, hsm⟩ := hZ
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).mpr hs
  subst hk
  beta_reduce at hs hs2 hs1 hsm
  have h2k : orderOf x ∣ 2 * k := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul]; exact hs2
  have hnk : ¬ orderOf x ∣ k := fun h => hs1 ((orderOf_dvd_iff_pow_eq_one).mp h)
  have hev : Even (orderOf x) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have : Nat.Coprime (orderOf x) 2 := hodd.coprime_two_right
    exact hnk (this.dvd_of_dvd_mul_left h2k)
  obtain ⟨h, hh0⟩ := hev
  have hh : orderOf x = 2 * h := by omega
  have hh2 : (x ^ h) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hh]; exact pow_orderOf_eq_one x
  have hhk : h ∣ k := by
    have : 2 * h ∣ 2 * k := by rw [← hh]; exact h2k
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
  obtain ⟨t, ht⟩ := hhk
  have htodd : Odd t := by
    by_contra hte
    rw [Nat.not_odd_iff_even] at hte
    obtain ⟨c, hc⟩ := hte
    exact hnk ⟨c, by rw [ht, hc, hh]; ring⟩
  obtain ⟨c, hc⟩ := htodd
  have hxk : x ^ k = x ^ h := by
    rw [ht, pow_mul, hc, pow_succ, pow_mul', pow_right_comm, hh2, one_pow, one_mul]
  refine ⟨h, by omega, hh2, ?_, ?_⟩
  · rw [← hxk]; exact hs1
  · rw [← hxk]; exact hsm

/-- Correctness of the factoring readout: if `x` has a non-trivial square root of `1` in `⟨x⟩` and
`Bl` is a basis of the relation lattice, the readout returns a non-trivial divisor of `N`. -/
theorem factorRead_correct {N d : ℕ} [NeZero N] (b : Fin d → ℕ) (x : (ZMod N)ˣ)
    (hZ : NontrivSqrt x) (Bl : List (Fin (d + 1) → ℤ))
    (hB : IsLatBasis Bl (relLat (cU b (fun _ : Fin 1 => x)))) :
    ∃ g, factorRead N x Bl = some g ∧ NontrivDiv N g := by
  obtain ⟨h, hh, hh2, hh1, hhm⟩ := nontrivSqrt_half x hZ
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set z : ZMod N := ((x : ZMod N)) ^ h with hz
  have hzu : z = ((x ^ h : (ZMod N)ˣ) : ZMod N) := by rw [hz, Units.val_pow_eq_pow_val]
  have hz2 : z ^ 2 = 1 := by
    have := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) hh2
    simpa [hzu, ← Units.val_pow_eq_pow_val] using this
  have hz1 : z ≠ 1 := by
    intro h1; apply hh1; apply Units.ext; rw [← hzu]; simpa using h1
  have hzm : z ≠ -1 := by
    intro h1; apply hhm; apply Units.ext; rw [← hzu]; simpa using h1
  refine ⟨Nat.gcd N ((z - 1 : ZMod N).val), ?_, ?_⟩
  · unfold factorRead
    rw [ordRead_eq b x Bl hB, hh]
    have : Even (2 * h) := even_two_mul h
    simp [this, Nat.mul_div_cancel_left, hz]
  · refine ⟨?_, ?_, Nat.gcd_dvd_left _ _⟩
    · by_contra hle
      have h1 : Nat.gcd N ((z - 1 : ZMod N).val) = 1 := by
        have := Nat.gcd_pos_of_pos_left ((z - 1 : ZMod N).val) hN0
        omega
      have hcop : Nat.Coprime ((z - 1 : ZMod N).val) N := by
        rw [Nat.Coprime, Nat.gcd_comm]; exact h1
      have hu : IsUnit (z - 1 : ZMod N) := by
        have := (ZMod.isUnit_iff_coprime ((z - 1 : ZMod N).val) N).mpr hcop
        simpa using this
      have hprod : (z - 1) * (z + 1) = 0 := by
        have : (z - 1) * (z + 1) = z ^ 2 - 1 := by ring
        rw [this, hz2]; ring
      have := (hu.mul_right_eq_zero).mp hprod
      exact hzm (by linear_combination this)
    · by_contra hlt
      have hdvd : N ∣ (z - 1 : ZMod N).val := by
        have hg : Nat.gcd N ((z - 1 : ZMod N).val) = N := by
          have := Nat.gcd_le_left ((z - 1 : ZMod N).val) hN0
          omega
        have := Nat.gcd_dvd_right N ((z - 1 : ZMod N).val)
        rwa [hg] at this
      have : ((z - 1 : ZMod N).val : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [ZMod.natCast_zmod_val] at this
      exact hz1 (by linear_combination this)

end U04T1
