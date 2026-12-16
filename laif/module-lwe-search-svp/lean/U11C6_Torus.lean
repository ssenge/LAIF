import Mathlib
import MlweI
import U11C6_Crt
/-!
# The torus and the noise of Module-LWE from the cyclotomic number field

For a prime `q` with `q ≡ 1 mod c` the residue ring `R_q = (ZMod q)[X] / (Φ_c)` splits, by the
Chinese remainder isomorphism, into `φ(c)` copies of `ZMod q`, one for every unit `u` of
`ZMod c`, the slot `u` being the evaluation at `ζ^u`.  The Galois action `X ↦ X^t` permutes the
slots by `u ↦ t u`.  Here this is turned into the data `Alg8` of the solver world: the residue
field `ZMod q`, the slot group `(ZMod c)ˣ`, the torus in slot coordinates, the slot permutations,
and the noise law, a discrete Gaussian in the canonical (slot) norm, which is invariant under the
slot permutations.
-/
open Polynomial Real MlweI

namespace U11C6

/-! ## A primitive root of unity modulo a prime -/

lemma exists_primitiveRoot_zmod {q c : ℕ} [Fact q.Prime] (hc : 0 < c) (hdvd : c ∣ q - 1) :
    ∃ ζ : ZMod q, IsPrimitiveRoot ζ c := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := ZMod.card_units q
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have h1 : IsPrimitiveRoot g (q - 1) := by
    have := IsPrimitiveRoot.orderOf g
    rwa [hord] at this
  obtain ⟨k, hk⟩ := hdvd
  have hk' : q - 1 = ((q - 1) / c) * c := by
    have h3 : (q - 1) / c = k := by rw [hk]; exact Nat.mul_div_cancel_left k hc
    rw [h3, hk, mul_comm]
  have h2 : IsPrimitiveRoot (g ^ ((q - 1) / c)) c := h1.pow (by have := (Fact.out : q.Prime).two_le; omega) hk'
  exact ⟨((g ^ ((q - 1) / c) : (ZMod q)ˣ) : ZMod q), IsPrimitiveRoot.coe_units_iff.2 h2⟩

/-! ## The slot group and the residue ring in slot coordinates -/

instance neZeroMax (c : ℕ) : NeZero (max c 1) := ⟨by omega⟩

/-- The slot group `(ZMod c)ˣ` (for `c = 0` the trivial group). -/
abbrev Uc (c : ℕ) := (ZMod (max c 1))ˣ

lemma card_Uc {c : ℕ} (hc : 1 ≤ c) : Fintype.card (Uc c) = Nat.totient c := by
  have : max c 1 = c := max_eq_left hc
  unfold Uc
  rw [ZMod.card_units_eq_totient]
  rw [this]

/-- **Residue ring and Galois action from the number field**: for a prime `q` with `c ∣ q - 1`
there is a ring isomorphism from `(ZMod q)[X] / (Φ_c)` onto the functions on the slots
`(ZMod c)ˣ` such that the class of `p` has the value `p(ζ^u)` at the slot `u`, and the Galois
automorphism `p ↦ p(X^t)` corresponds to the slot permutation `x ↦ (u ↦ x (t u))`. -/
theorem residue_ring_slots {q c : ℕ} [Fact q.Prime] [NeZero c] (hdvd : c ∣ q - 1) :
    ∃ (ζ : ZMod q) (e : (ZMod q)[X] ⧸ Ideal.span {cyclotomic c (ZMod q)} ≃+*
        ((ZMod c)ˣ → ZMod q)), IsPrimitiveRoot ζ c ∧
      (∀ p u, e (Ideal.Quotient.mk _ p) u = p.eval (rootOf ζ u)) ∧
      ∀ (t : (ZMod c)ˣ) (p : (ZMod q)[X]),
        e (Ideal.Quotient.mk _ (p.comp (X ^ (t : ZMod c).val))) =
          fun u => e (Ideal.Quotient.mk _ p) (t * u) := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_zmod (q := q) (Nat.pos_of_neZero c) hdvd
  refine ⟨ζ, crtCyclo hζ, hζ, fun p u => crtCyclo_mk hζ p u, fun t p => ?_⟩
  funext u
  rw [crtCyclo_mk, crtCyclo_mk, eval_galois hζ]

/-! ## The Gaussian noise law on the torus in slot coordinates -/

/-- Squared canonical norm of a torus element in slot coordinates: the sum over the slots of the
squared centred representatives. -/
noncomputable def slotNormSq (c q : ℕ) (x : Uc c → ZMod (pr q)) : ℝ :=
  ∑ u, ((ZMod.valMinAbs (x u) : ℤ) : ℝ) ^ 2

/-- Unnormalised Gaussian weight of width `α q` in every slot. -/
noncomputable def gw (c q : ℕ) (α : ℝ) (x : Uc c → ZMod (pr q)) : ℝ :=
  Real.exp (-π * slotNormSq c q x / (α * (pr q : ℝ)) ^ 2)

lemma gw_pos (c q : ℕ) (α : ℝ) (x : Uc c → ZMod (pr q)) : 0 < gw c q α x :=
  Real.exp_pos _

/-- Normalising constant. -/
noncomputable def Zw (c q : ℕ) (α : ℝ) : ℝ := ∑ x, gw c q α x

lemma Zw_pos (c q : ℕ) (α : ℝ) : 0 < Zw c q α :=
  Finset.sum_pos (fun x _ => gw_pos c q α x) Finset.univ_nonempty

/-- The discrete Gaussian law on the torus. -/
noncomputable def nuNF (c q : ℕ) (α : ℝ) (x : Uc c → ZMod (pr q)) : ℝ := gw c q α x / Zw c q α

lemma slotNormSq_perm (c q : ℕ) (t : Uc c) (x : Uc c → ZMod (pr q)) :
    slotNormSq c q (σEquiv (F := ZMod (pr q)) (U := Uc c) t x) = slotNormSq c q x := by
  unfold slotNormSq
  exact Fintype.sum_equiv (Equiv.mulLeft t⁻¹) _ _ (fun u => rfl)

lemma nuNF_perm (c q : ℕ) (α : ℝ) (t : Uc c) (x : Uc c → ZMod (pr q)) :
    nuNF c q α (σEquiv (F := ZMod (pr q)) (U := Uc c) t x) = nuNF c q α x := by
  unfold nuNF gw
  rw [slotNormSq_perm]

/-- The algebra of the instance of Module-LWE over `Z[ζ_c]` modulo `q`: residue field `ZMod q`,
slot group `(ZMod c)ˣ`, torus in slot coordinates (the Chinese remainder image of
`(1/q) R / R`, see `residue_ring_slots`), slot permutations, and the Gaussian noise law. -/
noncomputable def algNF (c q : ℕ) : Alg8 c q where
  F := ZMod (pr q)
  U := Uc c
  T := Uc c → ZMod (pr q)
  he := fun hc => ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, card_Uc (by omega)])⟩
  hF := fun hq => by
    rw [ZMod.card]; unfold pr; simp [hq]
  σ := fun t => σEquiv t
  ι := AddMonoidHom.id _
  hσ := fun t x => rfl
  ν := nuNF c q
  hν0 := fun α x => div_nonneg (gw_pos c q α x).le (Zw_pos c q α).le
  hνpos := fun α x => div_pos (gw_pos c q α x) (Zw_pos c q α)
  hν1 := fun α => by
    unfold nuNF
    rw [← Finset.sum_div]
    exact div_self (Zw_pos c q α).ne'
  hνσ := fun α t x => nuNF_perm c q α t x

/-- The data of the world of Lemma 8 for the cyclotomic number fields, with the output predicate
`O` left open. -/
noncomputable def dataNF (O : ℕ → ℕ → ℝ → ℝ → Prop) : Data8 where
  A := algNF
  DG := fun c k q m α x => (Fintype.card (Fin k → (algNF c q).U → (algNF c q).F) : ℝ)⁻¹ *
    wSmp ((algNF c q).ν α) x.2
  Y := fun _ _ => 1
  OutW := O

end U11C6
