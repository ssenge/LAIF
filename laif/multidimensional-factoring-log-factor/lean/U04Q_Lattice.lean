import Mathlib
import MultiFactorSBStep

namespace U04Q

open Finset MultiFactor
open scoped Classical

set_option linter.unusedSectionVars false

/-- Any additive subgroup `L ≤ ℤ^n` containing `M • ℤ^n` (`1 ≤ M`) has a generating set of `n`
vectors in `L` with every coordinate bounded in absolute value by `M`. -/
theorem exists_short_basis_of_contains :
    ∀ (n : ℕ) (M : ℕ) (_ : 1 ≤ M) (L : AddSubgroup (Fin n → ℤ)),
      (∀ v : Fin n → ℤ, (M : ℤ) • v ∈ L) →
      ∃ g : Fin n → Fin n → ℤ, (∀ i, g i ∈ L) ∧ (∀ i j, |g i j| ≤ (M : ℤ)) ∧
        ∀ v, v ∈ L → ∃ c : Fin n → ℤ, v = ∑ i, c i • g i
  | 0 => by
    intro M _ L _
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun v _ => ?_⟩
    refine ⟨fun i => i.elim0, ?_⟩
    funext j
    exact j.elim0
  | n + 1 => by
    intro M hM L hL
    have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
    have hMne : (M : ℤ) ≠ 0 := ne_of_gt hMpos
    have hex : ∃ k : ℕ, 0 < k ∧ ∃ w ∈ L, w 0 = (k : ℤ) := by
      refine ⟨M, by omega, (M : ℤ) • (fun _ : Fin (n + 1) => (1 : ℤ)), hL _, ?_⟩
      simp [Pi.smul_apply]
    let d : ℕ := Nat.find hex
    have hd_spec : 0 < d ∧ ∃ w ∈ L, w 0 = (d : ℤ) := Nat.find_spec hex
    have hd_pos : 0 < d := hd_spec.1
    have hd_posZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd_pos
    have hd_le_M : d ≤ M := Nat.find_min' hex
      ⟨by omega, (M : ℤ) • (fun _ : Fin (n + 1) => (1 : ℤ)), hL _, by simp [Pi.smul_apply]⟩
    obtain ⟨w₀, hw₀L, hw₀0⟩ := hd_spec.2
    have hd_dvd : ∀ v ∈ L, (d : ℤ) ∣ v 0 := by
      intro v hv
      set q : ℤ := v 0 / (d : ℤ)
      set rem : ℤ := v 0 % (d : ℤ)
      have hdiv : rem + (d : ℤ) * q = v 0 := Int.emod_add_mul_ediv (v 0) (d : ℤ)
      have hr0 : 0 ≤ rem := Int.emod_nonneg (v 0) (ne_of_gt hd_posZ)
      have hrlt : rem < (d : ℤ) := Int.emod_lt_of_pos (v 0) hd_posZ
      have hr_zero : rem = 0 := by
        by_contra hne
        have hrpos : 0 < rem := lt_of_le_of_ne hr0 (Ne.symm hne)
        have hlt_nat : rem.toNat < d := by
          have : (rem.toNat : ℤ) < (d : ℤ) := by rwa [Int.toNat_of_nonneg hr0]
          exact_mod_cast this
        have hpos_nat : 0 < rem.toNat := by
          have : (0 : ℤ) < (rem.toNat : ℤ) := by rwa [Int.toNat_of_nonneg hr0]
          exact_mod_cast this
        have hmem : v - q • w₀ ∈ L := L.sub_mem hv (L.zsmul_mem hw₀L q)
        have hval : (v - q • w₀) 0 = (rem.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hr0]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw₀0]
          rw [mul_comm q (d : ℤ)]
          linarith
        exact Nat.find_min hex hlt_nat ⟨hpos_nat, v - q • w₀, hmem, hval⟩
      exact ⟨q, by linarith⟩
    let u₀ : Fin (n + 1) → ℤ := fun j => if j = 0 then 0 else -(w₀ j / (M : ℤ))
    let g₀ : Fin (n + 1) → ℤ := w₀ + (M : ℤ) • u₀
    have hg₀L : g₀ ∈ L := L.add_mem hw₀L (hL u₀)
    have hg₀0 : g₀ 0 = (d : ℤ) := by
      simp [g₀, u₀, hw₀0]
    have hg₀_bound : ∀ j : Fin (n + 1), |g₀ j| ≤ (M : ℤ) := by
      intro j
      by_cases hj : j = 0
      · subst hj
        rw [hg₀0, abs_of_nonneg (by positivity)]
        exact_mod_cast hd_le_M
      · have hval : g₀ j = w₀ j % (M : ℤ) := by
          have hdiv := Int.emod_add_mul_ediv (w₀ j) (M : ℤ)
          have hu : u₀ j = -(w₀ j / (M : ℤ)) := by simp [u₀, hj]
          have hg : g₀ j = w₀ j + (M : ℤ) * u₀ j := by simp [g₀]
          rw [hg, hu]
          linarith
        rw [hval]
        have h0 : 0 ≤ w₀ j % (M : ℤ) := Int.emod_nonneg (w₀ j) hMne
        have hlt : w₀ j % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos (w₀ j) hMpos
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    let cons0 : (Fin n → ℤ) → (Fin (n + 1) → ℤ) := fun v => Fin.cons (0 : ℤ) v
    let L' : AddSubgroup (Fin n → ℤ) :=
      { carrier := {v | cons0 v ∈ L}
        zero_mem' := by
          change cons0 (0 : Fin n → ℤ) ∈ L
          have h0 : cons0 (0 : Fin n → ℤ) = (0 : Fin (n + 1) → ℤ) := by
            funext j
            cases j using Fin.cases <;> simp [cons0]
          rw [h0]
          exact L.zero_mem
        add_mem' := by
          intro a b ha hb
          change cons0 (a + b) ∈ L
          have hadd : cons0 (a + b) = cons0 a + cons0 b := by
            funext j
            cases j using Fin.cases <;> simp [cons0]
          rw [hadd]
          exact L.add_mem ha hb
        neg_mem' := by
          intro a ha
          change cons0 (-a) ∈ L
          have hneg : cons0 (-a) = -cons0 a := by
            funext j
            cases j using Fin.cases <;> simp [cons0]
          rw [hneg]
          exact L.neg_mem ha }
    have hL' : ∀ v : Fin n → ℤ, (M : ℤ) • v ∈ L' := by
      intro v
      change cons0 ((M : ℤ) • v) ∈ L
      have hsmul : cons0 ((M : ℤ) • v) = (M : ℤ) • cons0 v := by
        funext j
        cases j using Fin.cases <;> simp [cons0]
      rw [hsmul]
      exact hL (cons0 v)
    obtain ⟨g', hg'L, hg'_bound, hg'_gen⟩ := exists_short_basis_of_contains n M hM L' hL'
    let g : Fin (n + 1) → Fin (n + 1) → ℤ := Fin.cons g₀ (fun i => cons0 (g' i))
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [g] using hg₀L
      | succ i' =>
        have hgi : g i'.succ = cons0 (g' i') := by simp [g]
        rw [hgi]
        exact hg'L i'
    · intro i j
      cases i using Fin.cases with
      | zero => simpa [g] using hg₀_bound j
      | succ i' =>
        cases j using Fin.cases with
        | zero => simp [g, cons0]
        | succ j' => simpa [g, cons0] using hg'_bound i' j'
    · intro v hv
      obtain ⟨q, hq⟩ := hd_dvd v hv
      let w : Fin (n + 1) → ℤ := v - q • g₀
      have hwL : w ∈ L := L.sub_mem hv (L.zsmul_mem hg₀L q)
      have hw0 : w 0 = 0 := by
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hg₀0]
        rw [hq, mul_comm]
        ring
      let w' : Fin n → ℤ := Fin.tail w
      have hcons_w' : cons0 w' = w := by
        funext j
        cases j using Fin.cases with
        | zero => simp [cons0, hw0]
        | succ j' => simp [cons0, w', Fin.tail]
      have hw'L : w' ∈ L' := by
        change cons0 w' ∈ L
        rw [hcons_w']
        exact hwL
      obtain ⟨c', hc'⟩ := hg'_gen w' hw'L
      refine ⟨Fin.cons q c', ?_⟩
      funext j
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, g, cons0, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply]
      cases j using Fin.cases with
      | zero =>
        simp [hg₀0, hq, mul_comm]
      | succ j' =>
        have hj' : w' j' = ∑ i : Fin n, c' i * g' i j' := by
          have := congrFun hc' j'
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
        simp only [Fin.cons_succ]
        have htail : w' j' = v j'.succ - q * g₀ j'.succ := by
          simp [w', Fin.tail, w, Pi.sub_apply]
        linarith

/-- Every unit in `(ℤ/Nℤ)^×` has order dividing `φ(N)`, so `φ(N) • v` lies in the relation
lattice for every integer vector `v`. -/
theorem smul_totient_mem_relLat {N n : ℕ} [NeZero N] (c : Fin n → (ZMod N)ˣ) (v : Fin n → ℤ) :
    ((N.totient : ℕ) : ℤ) • v ∈ relLat c := by
  rw [mem_relLat]
  have hcard : N.totient = Nat.card (ZMod N)ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient N]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [zpow_mul, zpow_natCast, hcard, pow_card_eq_one', one_zpow]

/-- Numeric bound: `e^{10 d} √(d + r) ≤ e^{42 (d + r)}` for all `d, r : ℕ`. -/
theorem exp_sqrt_le_exp (d r : ℕ) :
    Real.exp (10 * (d : ℝ)) * Real.sqrt ((d : ℝ) + (r : ℝ)) ≤
      Real.exp (42 * ((d : ℝ) + (r : ℝ))) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hsqrt : Real.sqrt ((d : ℝ) + (r : ℝ)) ≤ Real.exp ((d : ℝ) + (r : ℝ)) := by
    have h1 : Real.sqrt ((d : ℝ) + (r : ℝ)) ≤ (d : ℝ) + (r : ℝ) + 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    exact h1.trans (Real.add_one_le_exp ((d : ℝ) + (r : ℝ)))
  calc Real.exp (10 * (d : ℝ)) * Real.sqrt ((d : ℝ) + (r : ℝ))
      ≤ Real.exp (10 * (d : ℝ)) * Real.exp ((d : ℝ) + (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.exp_pos _).le
    _ = Real.exp (10 * (d : ℝ) + ((d : ℝ) + (r : ℝ))) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (42 * ((d : ℝ) + (r : ℝ))) := Real.exp_le_exp.mpr (by linarith)

/-- Every Dirichlet character modulo `7` has order dividing `6`. -/
theorem dirichlet_orderOf_dvd_six (χ : DirichletCharacter ℂ 7) : orderOf χ ∣ 6 := by
  have hdvd : orderOf χ ∣ Fintype.card (DirichletCharacter ℂ 7) := orderOf_dvd_card
  have hcard : Fintype.card (DirichletCharacter ℂ 7) = 6 := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 7,
      Nat.totient_prime (by norm_num : Nat.Prime 7)]
  rwa [hcard] at hdvd

end U04Q
