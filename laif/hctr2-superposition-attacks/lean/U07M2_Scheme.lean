import U07M2_Generic
import HctrH

/-!
# The exact output law for the quantum oracle of a scheme

A bit identification `e : X ≃+ Vec D` turns an encryption map `Enc : X → X` into the oracle
`f = e ∘ Enc ∘ e.symm` on `D` bits. The circuit with the controlled-not layer then samples with the
law of `x ↦ e (Enc x' + x')` read on bits.
-/

open SimonHCTR SimonHCTR.Simon Targets Targets.Circuit U07Y HctrE

namespace U07M2

variable {D m : ℕ}

/-- Bit-level oracle of a map `Enc` on an additive group with bit identification `e`. -/
def oracleOf {X : Type*} [AddCommGroup X] (e : X ≃+ Vec D) (Enc : X → X) : Vec D → Vec D :=
  fun v => e (Enc (e.symm v))

/-- Relabelling the values of a map by a bijection does not change its Simon law. -/
theorem simonProb_equiv {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (φ : β ≃ γ) (g : Vec D → β) : simonProb (fun x => φ (g x)) = simonProb g := by
  funext y
  unfold simonProb
  rw [← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 3
  ext x
  simp

/-- Full output: the circuit law is the Simon law of `g = Enc + id` read on bits. -/
theorem scheme_law_full {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (e : X ≃+ Vec D) (Enc : X → X)
    (g : X → X) (hg : ∀ x, g x = Enc x + x) (y : Vec D) :
    gateProb ket0 (xorCircuit (oracleOf e Enc)) y = simonProb (HctrE.bitFn e g) y := by
  rw [gate_law_ket0]
  have h : (fun x => oracleOf e Enc x + x) = fun v => e.toEquiv (HctrE.bitFn e g v) := by
    funext v
    simp only [oracleOf, HctrE.bitFn, hg]
    change _ = e (Enc (e.symm v) + e.symm v)
    rw [map_add, AddEquiv.apply_symm_apply]
  rw [h, simonProb_equiv e.toEquiv]

/-- Rest of the output: the retained output bits are the second component of `g = Enc + id`. -/
theorem scheme_law_rest {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B]
    [DecidableEq B] (e : A × B ≃+ Vec D)
    (e' : B ≃+ Vec m) (Enc : A × B → A × B) (g : A × B → B)
    (hg : ∀ x, g x = (Enc x).2 + x.2) (c : ℂ) (hc : ‖c‖ ^ 2 * (Nat.card A : ℝ) = 1) (y : Vec D) :
    gateProb (liftOutput (e'.toAddMonoidHom.comp ((AddMonoidHom.snd A B).comp e.symm.toAddMonoidHom)) c ket0)
      (xorCircuit (oracleOf e Enc)) y = simonProb (HctrE.bitFn e g) y := by
  set π : Vec D →+ Vec m :=
    e'.toAddMonoidHom.comp ((AddMonoidHom.snd A B).comp e.symm.toAddMonoidHom) with hπ
  have hsurj : Function.Surjective π := by
    intro w
    refine ⟨e (0, e'.symm w), ?_⟩
    simp [hπ]
  have hmem : ∀ v, v ∈ π.ker ↔ (e.symm v).2 = 0 := by
    intro v
    rw [AddMonoidHom.mem_ker]
    exact map_eq_zero_iff e' e'.injective
  have hker : Nat.card π.ker = Nat.card A := by
    refine Nat.card_congr (Equiv.mk (fun v => (e.symm v.1).1)
      (fun a => ⟨e (a, 0), by rw [hmem]; simp⟩) ?_ ?_)
    · rintro ⟨v, hv⟩
      have h2 := (hmem v).1 hv
      apply Subtype.ext
      show e ((e.symm v).1, 0) = v
      have h3 : ((e.symm v).1, (0 : B)) = e.symm v := Prod.ext rfl h2.symm
      rw [h3, e.apply_symm_apply]
    · intro a
      simp
  rw [gate_law_lift _ π hsurj c (by rw [hker]; exact hc)]
  have h : (fun x => π (oracleOf e Enc x + x)) = fun v => e'.toEquiv (HctrE.bitFn e g v) := by
    funext v
    simp only [oracleOf, HctrE.bitFn, hg, hπ, map_add, AddEquiv.apply_symm_apply]
    simp
  rw [h, simonProb_equiv e'.toEquiv]

end U07M2
