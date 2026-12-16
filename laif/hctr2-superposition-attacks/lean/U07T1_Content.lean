import Mathlib
import HctrE
import U07T1_Main

/-!
# Non-vacuity of the derived-key theorem and of the union bound
-/

open Finset

namespace U07T1

open SimonHCTR SimonHCTR.Simon HctrE

/-- Over `GF(2^128)` with one key block, the hypotheses of `thm1_twkd` and a good pair (master key,
ideal cipher) exist, together with a hash key, an inner HCTR2 instance and a bit identification. -/
theorem thm1_twkd_content :
    ∃ (ω : (Fin 1 → F128) × ((Fin 1 → F128) → Equiv.Perm F128)),
      ¬ BadD (fun _ : Fin 1 => (0 : F128)) ω ∧
      ∃ (w : F128) (k : HCTR2Key F128 1),
        (⇑(ω.2 (derive (fun _ : Fin 1 => (0 : F128)) ω.1 (ω.2 ω.1))) = k.E) ∧
        k.lam = lamPoly 1 w ∧ Function.Injective (fun S => k.X S 0) ∧
        Nonempty ((F128 × (Fin 1 → F128)) ≃+ Vec 256) ∧ (∃ s ∈ S2 k, s.2 0 ≠ 0) := by
  classical
  have h := badD_small card_F128 (m := 1) le_rfl (fun _ : Fin 1 => (0 : F128))
    (fun i j _ => Subsingleton.elim i j)
  have hex : ∃ ω : (Fin 1 → F128) × ((Fin 1 → F128) → Equiv.Perm F128),
      ¬ BadD (fun _ : Fin 1 => (0 : F128)) ω := by
    by_contra hcon
    push Not at hcon
    have : (univ.filter fun ω : (Fin 1 → F128) × ((Fin 1 → F128) → Equiv.Perm F128) =>
        BadD (fun _ : Fin 1 => (0 : F128)) ω) = univ := by
      ext ω; simp [hcon ω]
    rw [this, Finset.card_univ] at h
    have hP : 0 < Fintype.card ((Fin 1 → F128) × ((Fin 1 → F128) → Equiv.Perm F128)) :=
      Fintype.card_pos
    have h2 : Fintype.card ((Fin 1 → F128) × ((Fin 1 → F128) → Equiv.Perm F128)) * 1 ≤
        Fintype.card ((Fin 1 → F128) × ((Fin 1 → F128) → Equiv.Perm F128)) * 2 ^ 126 :=
      Nat.mul_le_mul_left _ Nat.one_le_two_pow
    omega
  obtain ⟨ω, hω⟩ := hex
  refine ⟨ω, hω, 1, ?_⟩
  set π := ω.2 (derive (fun _ : Fin 1 => (0 : F128)) ω.1 (ω.2 ω.1)) with hπ
  let k : HCTR2Key F128 1 :=
    { E := π, Einv := π.symm, L := 0, X := fun S _ => π (S + 1), c := 0, lam := lamPoly 1 1 }
  refine ⟨k, rfl, rfl, ?_, pair_bitEquiv_F128 1 256 (by norm_num), S2_exists_ne k⟩
  intro a b hab
  have h' : π (a + 1) = π (b + 1) := hab
  simpa using π.injective h'

/-- Without the property that the derived key avoids the master key, the bound fails: for the
derivation that returns the master key, every pair is bad. -/
theorem twkd_fails_without_kd2 {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] :
    ¬ ((univ.filter fun ω : K × (K → Equiv.Perm K) =>
        (fun L (_ : Equiv.Perm K) => L) ω.1 (ω.2 ω.1) = ω.1).card * 2 ^ 126 <
      Fintype.card (K × (K → Equiv.Perm K))) := by
  have : (univ.filter fun ω : K × (K → Equiv.Perm K) =>
        (fun L (_ : Equiv.Perm K) => L) ω.1 (ω.2 ω.1) = ω.1) = univ := by
    ext ω; simp
  rw [this, Finset.card_univ]
  have hP : 0 < Fintype.card (K × (K → Equiv.Perm K)) := Fintype.card_pos
  have h2 : Fintype.card (K × (K → Equiv.Perm K)) * 1 ≤
      Fintype.card (K × (K → Equiv.Perm K)) * 2 ^ 126 := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  omega

/-- The union bound has instances (the empty bad sets), and it fails if the per-tweak hypothesis
is dropped: a bad set equal to the whole space. -/
theorem union_pool_content :
    (∃ (bad : Fin 2 → Finset Bool), ∀ t ∈ (univ : Finset (Fin 2)),
      (bad t).card * 2 ^ 62 ≤ Fintype.card Bool) ∧
    ¬ ((univ : Finset (Fin 1)).biUnion (fun _ => (univ : Finset Bool))).card * 2 ^ 52 <
      Fintype.card Bool := by
  refine ⟨⟨fun _ => ∅, by simp⟩, ?_⟩
  simp

end U07T1
