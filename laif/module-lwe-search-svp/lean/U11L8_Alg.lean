import Mathlib
import MlweI
import U11L8_Crt

/-!
# The algebra of Lemma 8 on the Chinese remainder slots

The residue field is `ZMod q` (for a prime `q`), the slot group is the Galois group `(ZMod c)ˣ`
of the cyclotomic field of conductor `c`, acting on the `N = φ(c)` slots of
`(ZMod q)[X]/(Φ_c) ≅ (ZMod c)ˣ → ZMod q` (module `U11L8_Crt`) by the shift of the index.
A torus with the map `x ↦ x/q`, the slot action and a positive invariant noise law complete the
algebraic data `Alg8` of the search-from-decision reduction.
-/

open MlweH MlweI

namespace U11L8

/-- The slot group of conductor `c`: the units of `ZMod c` (for `c = 0` the units of `ZMod 1`). -/
abbrev Uc (c : ℕ) := (ZMod (max c 1))ˣ

instance (c : ℕ) : NeZero (max c 1) := ⟨by omega⟩

/-- The residue field of modulus `q` (for non-prime `q` the field with two elements). -/
abbrev Fq (q : ℕ) := ZMod (pr q)

lemma card_Uc {c : ℕ} (hc : 3 ≤ c) : Fintype.card (Uc c) = Nat.totient c := by
  have : max c 1 = c := by omega
  rw [ZMod.card_units_eq_totient, this]

/-- A finite torus over the slots of conductor `c` and the residue field of modulus `q`: the group,
the map `ι` (reduction `x ↦ x/q`), the action of the slot group compatible with `ι`, and a
positive normalized noise law for every rate, invariant under the slot group. -/
structure TorusNoise (c q : ℕ) where
  T : Type
  [aT : AddCommGroup T]
  [fT : Fintype T]
  [dT : DecidableEq T]
  σ : Uc c → T ≃+ T
  ι : (Uc c → Fq q) →+ T
  hσ : ∀ t x, σ t (ι x) = ι (σV t x)
  ν : ℝ → T → ℝ
  hνpos : ∀ α x, 0 < ν α x
  hν1 : ∀ α, ∑ x, ν α x = 1
  hνσ : ∀ α t x, ν α (σ t x) = ν α x

attribute [instance] TorusNoise.aT TorusNoise.fT TorusNoise.dT

/-- The algebraic data of Lemma 8 on the concrete slots. -/
noncomputable def TorusNoise.toAlg {c q : ℕ} (X : TorusNoise c q) : Alg8 c q where
  F := Fq q
  U := Uc c
  T := X.T
  he := fun hc => ⟨Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_Uc hc])⟩
  hF := fun hq => by rw [ZMod.card]; unfold pr; simp [hq]
  σ := X.σ
  ι := X.ι
  hσ := X.hσ
  ν := X.ν
  hν0 := fun α x => (X.hνpos α x).le
  hνpos := X.hνpos
  hν1 := X.hν1
  hνσ := X.hνσ

/-- Slot torus data: the algebraic data and the fixed parts of a world of Lemma 8. -/
noncomputable def mkData (X : ∀ c q, TorusNoise c q) (Y : ℕ → MlweC.Par → ℝ)
    (OutW : ℕ → ℕ → ℝ → ℝ → Prop) : Data8 where
  A := fun c q => (X c q).toAlg
  DG := fun c k q m α x => (Fintype.card (Fin k → Uc c → Fq q) : ℝ)⁻¹ *
    wSmp ((X c q).ν α) x.2
  Y := Y
  OutW := OutW

end U11L8
